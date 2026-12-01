module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyMmapSeal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Fully resealed first metadata mmap allocation. The reservation token
is absorbed into the new core rather than left in a discarded frame. -/
def rawLazyMmapSealed [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  ∃∗ mb : BitVec 64, ∃∗ sec : BitVec 64,
    ⌜sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧ mb ≠ 0#64 ∧
      4096 ∣ mb.toNat ∧ mb.toNat + 8192 ≤ 2^48⌝ ∗
    ((mb + 4096#64 + 24#64) ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
      entry.brkStart sf.brk liveCost peakCost (rawLazyMmapState st mb sec) ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame entry 224

/-- Recover the mmap alternative from the actual returned storage. Every
address bound comes from mmap's proved return, not from an entry premise. -/
theorem raw_meta_lazy_unchanged_brk_seal [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) (errnoVal : BitVec 32)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      entry.brkStart entry.brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hsame : sf.brk = entry.brk) :
    rawLazyInitialStorage entry st γ tp errnoVal sf ∗
      rawMetaCoreRest γ (rawAllocatorAddrs rawMpl) st ∗
      (((rawAllocatorAddrs rawMpl).libc + 3#64) ↦₈ 0#8) ∗
      memRegion (entry.sp - 224#64) 80 ⊢
    rawLazyMmapSealed entry sf st inflight liveCost peakCost γ tp := by
  unfold rawLazyInitialStorage
  rw [sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro sec
  unfold rawMetaInitialStorage
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro usedBrk
  cases usedBrk with
  | true =>
    simp only [ite_true, sepConj_assoc]
    apply Entails.pure_left
    rintro ⟨hbrk, _, _⟩
    have : entry.brk = entry.brk + 8192#64 := hsame.symm.trans hbrk
    have : False := by bv_arith
    exact this.elim
  | false =>
    simp only [Bool.false_eq_true, ite_false, sepExists_sepConj_left, sepConj_assoc]
    apply Entails.sepExists_elim
    intro mb
    apply Entails.pure_left
    rintro ⟨hbrk, hx0⟩
    have hbounds : rawMetaReserveReturnStorage entry (entry.sp - 80#64)
        (rawPl25.ρ "__malloc_context") mb 2#64 0#64 tp sec 0#64 0#64 errnoVal 8192 ⊢
      ⌜mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + 8192 ≤ 2^48⌝ ∗
        rawMetaReserveReturnStorage entry (entry.sp - 80#64)
          (rawPl25.ρ "__malloc_context") mb 2#64 0#64 tp sec 0#64 0#64 errnoVal 8192 := by
      unfold rawMetaReserveReturnStorage
      exact Entails.pure_left fun hb => Entails.pure_right hb
        (Entails.pure_right hb (Entails.refl _))
    refine Entails.trans (sepConj_mono_left hbounds) ?_
    rw [sepConj_assoc]
    apply Entails.pure_left
    rintro ⟨hmb, halign, hfit⟩
    unfold rawLazyMmapSealed
    apply Entails.sepExists_right mb
    apply Entails.sepExists_right sec
    apply Entails.pure_right ⟨hx0, hmb, halign, hfit⟩
    have hseal := raw_meta_lazy_mmap_seal entry sf st inflight liveCost peakCost γ tp mb sec
      errnoVal hwf hInflight hzero hmb halign hfit hbrk
    refine Entails.trans ?_ hseal
    simp only [raw_meta_context_addr, raw_meta_libc_addr]
    sep_frame

/-- Complete actual first metadata allocation from original core through
RET, with both brk and mmap alternatives fully resealed. Normal physical
potential and arbitrary-permission RW accounting, and the exact terminal
shortage witness, are inherited from the actual execution proof. -/
theorem raw_meta_lazy_core_resealed [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        RawMetaInitialMapping s0 sf 8192)
        (fun sf => if sf.brk = s0.brk then
          rawLazyMmapSealed s0 sf st inflight liveCost peakCost γ tp
          else rawLazyBrkSealed s0 sf st inflight liveCost peakCost γ tp))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem 8192) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hpre : (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) ⊢
    ⌜MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun hwf =>
      Entails.pure_right hwf (Entails.pure_right hwf (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  refine SepWP.mono
    (raw_meta_lazy_core_brk_resealed s0 st inflight liveCost peakCost γ tp hInflight hzero
      hpc hrun hsp htp hcl) ?_
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  by_cases hsame : sf.brk = s0.brk
  · simp only [ite_eq_left hsame]
    apply Entails.sepExists_elim
    intro errnoVal
    exact raw_meta_lazy_unchanged_brk_seal s0 sf st inflight liveCost peakCost γ tp
      errnoVal hwf hInflight hzero hsame
  · simp only [ite_eq_right hsame]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
