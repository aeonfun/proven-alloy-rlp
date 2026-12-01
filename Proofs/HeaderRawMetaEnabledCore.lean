module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaBrkSeal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Initialized enabled-brk execution from the original complete core.
The local entry cells and all syscall request bounds follow from that core. -/
theorem raw_meta_enabled_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hcount : st.ctx.availMetaCount = 0#64)
    (hpages : st.ctx.availMetaAreaCount = 0#64) (henabled : st.ctx.brk ≠ -1#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => ∃∗ errnoVal : BitVec 32,
          ⌜MallocngWFInflight inflight A.base s0.brkStart s0.brk liveCost peakCost st⌝ ∗
          rawMetaGrowStorage s0 s0.mem (s0.sp - 80#64) A.ctx s0.brk st.ctx.metaAllocShift tp
            st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail errnoVal len sf ∗
          ((A.ctx + 8#64) ↦₃₂ 1#32) ∗ ((A.ctx + 16#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 16#64) 16 ∗ rawMetaDisabledCoreRest γ A st ∗
          memRegion (s0.sp - 224#64) 80))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  unfold MallocngCoreStInflightA
  rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hwf
  have hctxBrk : st.ctx.brk = s0.brk := (hwf.brk_mode_wf.1 ⟨hinit, henabled⟩).1
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    simpa [hfree, CircularDllWf] using hwf.free_bump_metas_wf.1
  have hnobump : st.bumpMetas = [] :=
    (hwf.free_bump_metas_wf.2.2.1).elim And.right fun ⟨hpos, _⟩ => by
      rw [hcount] at hpos
      exact absurd hpos (by decide)
  have havail : st.availMetaPages = [] := by
    rw [hwf.guard_avail_wf.2.2.1, hpages]
    rfl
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
    (raw_meta_initialized_brk_state s0 st.ctx.availMetaAreas tp st.ctx.secret
      st.ctx.metaAreaHead st.ctx.metaAreaTail 0#64 st.ctx.availMeta errnoVal
      hwf hInflight hfree hnobump havail (Nat.le_refl (totalLiveCount st))
      hpc hrun hsp htp hcl)
    (F := rawMetaDisabledCoreRest γ (rawAllocatorAddrs rawMpl) st ∗
      memRegion (s0.sp - 224#64) 80) ?_)
  · simp only [CtxCells, raw_meta_context_addr, ← raw_meta_libc_resolve, raw_meta_libc_addr,
      rawMetaDisabledCoreRest, rawMetaCoreExceptRw, hinit, hhead, hcount, hpages, hctxBrk]
    sep_entail
  · intro sf Q hpcf hrunf ⟨hp, hQ⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hp, ?_⟩
    apply Entails.trans (sepConj_mono_left hQ)
    apply Entails.sepExists_right errnoVal
    apply Entails.pure_right hwf
    simp only [raw_meta_context_addr, sepConj_assoc]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
