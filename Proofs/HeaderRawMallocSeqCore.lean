module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSeq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

theorem raw_malloc_context_addr [RlpRawPlaced] :
    rawPl27.ρ "__malloc_context" = (rawAllocatorAddrs rawMpl).ctx :=
  raw_meta_context_addr

theorem raw_malloc_libc_addr [RlpRawPlaced] :
    rawPl27.ρ "__libc" = (rawAllocatorAddrs rawMpl).libc :=
  raw_meta_libc_addr

/-- The original core outside the sequence-bearing context bytes. All
maps, authority, auxiliary ownership and static cells remain framed. -/
def rawMallocSeqCoreRest (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) : SepProp :=
  rawMetaCoreRest γ A st ∗ ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗
    MallocngAuxvState γ st.auxvPtr st.auxvSnap

theorem raw_malloc_core_context (inflight : Nat) (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (brkStart brk : BitVec 64) (liveCost peakCost : Nat) (st : MallocngSt)
    (hwf : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st =
      ((A.ctx ↦ₛ st.ctx.toBytes) ∗ rawMallocSeqCoreRest γ A st) := by
  unfold MallocngCoreStInflightA rawMallocSeqCoreRest rawMetaCoreRest
  simp only [hwf, pure_true, emp_sepConj]
  ac_rfl

/-- Sequence maintenance changes neither the old dynamic roots nor any
of the framed core resources, including the authoritative live map. -/
theorem raw_malloc_seq_rest (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) :
    rawMallocSeqCoreRest γ A (updateSeqSt st) = rawMallocSeqCoreRest γ A st := by
  unfold updateSeqSt
  split <;> rfl

theorem raw_malloc_seq_roots (st : MallocngSt) :
    dynamicRootRegions (updateSeqSt st) = dynamicRootRegions st := by
  unfold updateSeqSt
  split <;> rfl

theorem raw_malloc_seq_count (st : MallocngSt) :
    totalLiveCount (updateSeqSt st) = totalLiveCount st := by
  unfold updateSeqSt
  split <;> rfl

/-- The actual mmap-success continuation, including libc's lock-byte
check and both sequence branches, reseals the original inflight core.
It requires no initialized-state restriction or separate context lengths. -/
theorem raw_malloc_large_seq_core [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp mb : BitVec 64) (req : Nat)
    (hne : mb ≠ BitVec.allOnes 64)
    (hpc : s0.pc = rawPl27.base + 512#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = mb) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 576#64) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ MallocngProcPreserved s0 sf ∧
        RawMallocSeqPreserved s0 sf ∧ sf.readReg64 .x19 = mb ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧
        sf.readReg64 .x24 = pageOf (rawPl27.ρ "__malloc_lock") ∧
        sf.readReg64 .x25 = pageOf (rawPl27.ρ "__malloc_context") ∧
        physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
          s0.brkStart s0.brk liveCost peakCost (updateSeqSt st) ∗
          MallocngRuntime (rawAllocatorAddrs rawMpl) tp)) := by
  have hpre : (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp) ⊢
    ⌜MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun h => Entails.pure_right h (Entails.pure_right h (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf]
  unfold MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errnoVal
  let F := rawMallocSeqCoreRest γ (rawAllocatorAddrs rawMpl) st ∗
    ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (((rawAllocatorAddrs rawMpl).libc + 48#64) ↦₆₄ 4096#64)
  have hc := raw_malloc_mallocImpl_large_seq_prep (s0 := s0) (s := s0) (F := F) (oom := fun _ => ⌜False⌝)
    hwf.ctx_lens.1 hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
    (by simp [hwf.ctx_lens.2.2.2.2.1]) hne hpc hrun rfl
    (by simp [MallocngProcPreserved])
    (by simp [RawMallocSeqPreserved, MallocImplUntouchedCS]) hx0 hx20
  refine SepWP.weaken_pre ?_ (SepWP.mono_frozen
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl hc ?_)
  · simp only [raw_malloc_context_addr, raw_malloc_libc_addr, F]
    sep_entail
  intro sf Q _ _ hclF hp0
  rcases hp0 with ⟨⟨hsp, hbrk, hp, hproc, hcs, h19, h20, h24, h25⟩, hQ⟩
  have hrw := rwBytes_congr (fun a => congrFun hp a)
  refine ⟨⟨hsp, hbrk, hp, hproc, hcs, h19, h20, h24, h25,
    by simp only [physPlusRw, hrw, hcs.2.2.2.2.2], hclF⟩, Entails.trans hQ ?_⟩
  have hwf' := updateSeqSt_wf hwf
  rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf', raw_malloc_seq_rest]
  have he : (if st.ctx.seq = 0xff#8 then
      { st.ctx with unmapSeq := List.replicate 32 0#8, seq := 1#8 }
      else { st.ctx with seq := st.ctx.seq + 1#8 }) = (updateSeqSt st).ctx := by
    unfold updateSeqSt
    split <;> rfl
  rw [he]
  simp only [raw_malloc_context_addr, raw_malloc_libc_addr, F]
  apply Entails.sepExists_right errnoVal
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
