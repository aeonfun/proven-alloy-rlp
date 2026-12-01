module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaTail
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInitializedDisabled

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Untouched original-core resources during disabled-brk reservation.
Only the old tail next-pointer is extracted from its RW map. -/
def rawMetaDisabledCoreRest (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (st : MallocngSt) : SepProp :=
  ((A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((A.ctx + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗ rawMetaTailFrame st ∗
    rawMetaCoreExceptRw γ A st ∗ ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗
    MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗ ((A.libc + 3#64) ↦₈ 0#8)

/-- Original-core execution of the initialized disabled-brk path. Returned
freshness and original spatial resources prove root disjointness; reservation
size, tail ownership and branch registers are all derived internally. -/
theorem raw_meta_disabled_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hcount : st.ctx.availMetaCount = 0#64) (hpages : st.ctx.availMetaAreaCount = 0#64)
    (hdisabled : st.ctx.brk = -1#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => ∃∗ mb : BitVec 64, ∃∗ errnoVal : BitVec 32,
          ⌜sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
            mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
            s0.mem.canMap mb len = true ∧
            (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
              InRegion mb len a) ∧
            (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len) ∧
            MallocngWFInflight inflight A.base s0.brkStart s0.brk liveCost peakCost st⌝ ∗
          rawMetaReserveReturnStorage s0 (s0.sp - 80#64) A.ctx mb
            (2#64 <<< (st.ctx.metaAllocShift.toNat % 64)) st.ctx.metaAllocShift tp
            st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail errnoVal len ∗
          ((A.ctx + 920#64) ↦₆₄ (-1#64)) ∗ ((A.ctx + 8#64) ↦₃₂ 1#32) ∗
          ((A.ctx + 16#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp - 16#64) 16 ∗
          rawMetaDisabledCoreRest γ A st ∗ memRegion (s0.sp - 224#64) 80))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  refine SepWP.with_sat fun ⟨R_sat, hmSat⟩ => ?_
  unfold MallocngCoreStInflightA
  rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hwf
  have hmMaps : s0.mem ⊨ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ∗
      (MallocngLiveAuth γ st.liveMap ∗
        ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) ∗
        (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
        MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗
        ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗
        ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224 ∗ R_sat) := by
    apply Satisfies.of_entails hmSat
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun _ => by sep_entail
  have hinit : st.ctx.initDone = 1#32 := by
    rcases hwf.initDone_wf with hz | hone
    · have he : st.ctx.brk = 0#64 := by rw [(hwf.initZero_wf hz).1]; rfl
      rw [hdisabled] at he
      contradiction
    · exact hone
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    simpa [hfree, CircularDllWf] using hwf.free_bump_metas_wf.1
  have hnobump : st.bumpMetas = [] :=
    (hwf.free_bump_metas_wf.2.2.1).elim And.right fun ⟨hpos, _⟩ => by
      rw [hcount] at hpos
      exact absurd hpos (by decide)
  have havail : st.availMetaPages = [] := by
    rw [hwf.guard_avail_wf.2.2.1, hpages]
    rfl
  obtain ⟨hlen, hge, hle, hdiv, _⟩ := raw_meta_reserve_envelope hwf hInflight hfree
    hnobump havail (Nat.le_refl (totalLiveCount st))
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce hpadLen
  have hex := (raw_meta_tail_frame hwf 0#64).1
  have hs : stackFrame s0 224 = memRegion (s0.sp - 224#64) 80 ∗ stackFrame s0 144 :=
    memRegion_split_sub s0.sp 224 80 144
  unfold MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errnoVal
  rw [hcells, hex, hs]
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (raw_meta_initialized_disabled s0 st.ctx.metaAllocShift st.ctx.availMetaAreas tp
      st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail 0#64 st.ctx.availMeta errnoVal
      (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hge (by omega) hdiv hlen
      hpc hrun hsp htp hcl)
    (F := rawMetaDisabledCoreRest γ (rawAllocatorAddrs rawMpl) st ∗
      memRegion (s0.sp - 224#64) 80) ?_)
  · simp only [CtxCells, raw_meta_context_addr, ← raw_meta_libc_resolve, raw_meta_libc_addr,
      rawMetaDisabledCoreRest, rawMetaCoreExceptRw, hinit, hhead, hcount, hpages, hdisabled]
    sep_entail
  · intro sf Q hpcf hrunf
    rintro ⟨mb, hx0, hspF, hcs, hproc, hbrk, hpot, hup, hclF, hfresh, hnew, hQ⟩
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    have hb : rawMetaReserveReturnStorage s0 (s0.sp - 80#64)
        (rawPl25.ρ "__malloc_context") mb (2#64 <<< (st.ctx.metaAllocShift.toNat % 64))
        st.ctx.metaAllocShift tp st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail errnoVal
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ⊢
      ⌜mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧
        mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48⌝ ∗
      rawMetaReserveReturnStorage s0 (s0.sp - 80#64)
        (rawPl25.ρ "__malloc_context") mb (2#64 <<< (st.ctx.metaAllocShift.toNat % 64))
        st.ctx.metaAllocShift tp st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail errnoVal
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) := by
      unfold rawMetaReserveReturnStorage
      exact Entails.pure_left fun hp => Entails.pure_right hp
        (Entails.pure_right hp (Entails.refl _))
    simp only [sepConj_assoc]
    apply SepWP.weaken_pre (sepConj_mono_left hb)
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hne, halign, hfit⟩
    have hdisj := raw_meta_fresh_roots hwf havail halign hge hfit hfresh hmMaps
    apply SepWP.done hpcf hrunf
    refine ⟨⟨hspF, hcs, hproc, hbrk, hpot, hup, hclF⟩, ?_⟩
    apply Entails.sepExists_right mb
    apply Entails.sepExists_right errnoVal
    apply Entails.pure_right ⟨hx0, hne, halign, hfit, hfresh, hnew, hdisj, hwf⟩
    simp only [raw_meta_context_addr]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
