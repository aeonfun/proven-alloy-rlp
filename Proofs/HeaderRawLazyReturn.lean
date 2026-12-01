module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazySlow
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInitialDispatchReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInitializedAvailable

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete ownership after the first metadata allocation, with the exact
brk/guard versus mmap fallback alternatives and the original auxv state. -/
def rawLazyInitialStorage [RlpRawPlaced] (entry : State) (st : MallocngSt)
    (γ : GhostName) (tp : BitVec 64) (errnoVal : BitVec 32) (sf : State) : SepProp :=
  ∃∗ sec : BitVec 64,
    rawMetaInitialStorage entry (entry.sp - 80#64) (rawPl25.ρ "__malloc_context")
      entry.brk 0#64 tp sec 0#64 0#64 errnoVal 8192 sf ∗
    ((rawPl25.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
    ((rawPl25.ρ "__malloc_context" + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((rawPl25.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
    ((rawPl25.ρ "__malloc_context" + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
    memRegion (entry.sp - 16#64) 16 ∗
    ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
    MallocngAuxvState γ st.auxvPtr st.auxvSnap

/-- Actual uninitialized metadata-function entry through RET, including
both linker encodings, arbitrary auxv scans, real memcpy, the common slow
prologue, initial brk query/growth, guard decommit or mmap fallback, commit
and first-slot allocation. All numeric and local context facts follow from
the original inflight state; no initialized zero-sentinel WF is assumed. -/
theorem raw_meta_lazy_initial_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    {inflight liveCost peakCost : Nat} {base : BitVec 64}
    (hwf : MallocngWFInflight inflight base s0.brkStart s0.brk liveCost peakCost st)
    (hzero : st.ctx.initDone = 0#32) (γ : GhostName) (tp : BitVec 64) (errnoVal : BitVec 32)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (CtxCells (rawPl25.ρ "__malloc_context") st.ctx ∗ stackFrame s0 144 ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
        MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        RawMetaInitialMapping s0 sf 8192)
        (rawLazyInitialStorage s0 st γ tp errnoVal))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem 8192) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  have he := (hwf.initZero_wf hzero).1
  have hfree : st.ctx.freeMetaHead = 0#64 := by rw [he]; rfl
  have hbump : st.ctx.availMetaCount = 0#64 := by rw [he]; rfl
  have hpages : st.ctx.availMetaAreaCount = 0#64 := by rw [he]; rfl
  have hshift : st.ctx.metaAllocShift = 0#64 := by rw [he]; rfl
  have hhead : st.ctx.metaAreaHead = 0#64 := by rw [he]; rfl
  have htail : st.ctx.metaAreaTail = 0#64 := by rw [he]; rfl
  have harea : st.ctx.availMetaAreas = 0#64 := by rw [he]; rfl
  have havail : st.ctx.availMeta = 0#64 := by rw [he]; rfl
  have hctxbrk : st.ctx.brk = 0#64 := by rw [he]; rfl
  have hs : stackFrame s0 144 =
      memRegion (s0.sp - 144#64) 64 ∗ stackFrame s0 80 :=
    memRegion_split_sub s0.sp 144 64 80
  rw [hs]
  refine SepWP.bind_sepPost
    (SepWP.mono (raw_meta_lazy_slow_state_entry s0 st hwf hzero γ hpc hrun hsp hcl)
      (fun _ _ _ _ hp => hp))
    (F := memRegion (s0.sp - 144#64) 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
    (by sep_entail) ?_
  intro sm hpcm hrunm
    ⟨hspm, hx1, hx2, hctx, hx24, hcs, hproc, hbrk, hperm, hphys, hpot, _, hclM⟩
  simp only [sepExists_sepConj_left]
  apply SepWP.exists_elim
  intro sec
  unfold rawLazySlowStorage
  have hspA : sm.spAligned = true := by
    simpa only [State.spAligned, hspm] using spAligned_sub s0.sp 80#64 hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hmin := hwf.brk_bounds.2.2.2.1
  have hcall := raw_meta_initial_dispatch_return s0 sm (rawPl25.ρ "__malloc_context")
    0#64 0#64 tp sec 0#64 0#64 0#64 0#64 errnoVal 8192
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hbrk]; exact Nat.dvd_of_mod_eq_zero hwf.brk_bounds.2.2.1)
    (by rw [hproc.2.2.2.1, hbrk]; exact hmin)
    (by rw [hbrk]; exact hwf.brk_bounds.2.2.2.2)
    (by rw [hbrk]; exact Nat.le_trans hwf.brk_bounds.1 hmin)
    hpcm hrunm hspA htpM hx1 hx2 hx24 hctx hcs hclM
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem 8192) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hup, hshort, hphysF⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hperm] using hup, hshort, hphysF.trans hphys⟩, hR⟩)
  have heSp : s0.sp - 80#64 - 64#64 = s0.sp - 144#64 := by bv_arith
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall'
    (F := ((rawPl25.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
      ((rawPl25.ρ "__malloc_context" + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
      ((rawPl25.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
      ((rawPl25.ρ "__malloc_context" + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
      memRegion (s0.sp - 16#64) 16 ∗
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap) ?_)
  · simp only [CtxCells, hfree, hbump, hpages, hshift, hhead, htail, harea, havail, hctxbrk,
      stackFrame, hspm, heSp, raw_meta_libc_resolve, ctxMiddleBytes,
      eq_self, ite_true, emp_sepConj]
    sep_entail
  · intro sf T hpcf hrunf ⟨⟨hspF, hcsF, hprocF, hpotF, hup, hclF, hmap⟩, hT⟩
    have hsp0 : sf.sp = s0.sp := by rw [hspF, hspm]; bv_arith
    have hproc0 : MallocngProcPreserved s0 sf := by
      rcases hproc with ⟨hf, ht, hp, hb, ho, hy, ha⟩
      simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hy, ha] using hprocF
    apply SepWP.done hpcf hrunf
    refine ⟨⟨hsp0, hcsF, hproc0, by rwa [hpot] at hpotF,
      by simpa only [HeapRwUpgrade, hperm] using hup, hclF, raw_meta_initial_mapping_perm hperm hbrk hmap⟩, ?_⟩
    apply Entails.trans (sepConj_mono_left hT)
    unfold rawLazyInitialStorage
    apply Entails.sepExists_right sec
    simp only [hspm, hbrk]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
