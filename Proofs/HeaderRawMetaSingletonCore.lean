module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaBumpCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

def rawMetaSingletonState (st : MallocngSt) (m : BitVec 64) : MallocngSt :=
  { st with
    ctx := { st.ctx with freeMetaHead := 0#64 }
    freeMetas := []
    reservedMetas := m :: st.reservedMetas }

/-- The actual singleton free-list path, including entry and RET, with the
slot extracted from original ByteMap ownership and the updated inflight
core fully resealed. List links, initialization and nonzero slot address
are derived from the original invariant. All other ownership is retained. -/
theorem raw_meta_singleton_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (fm : FreeMetaDesc) (hfree : st.freeMetas = [fm])
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.readReg64 .x0 = fm.ptr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => (fm.ptr ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A s0.brkStart sf.brk liveCost peakCost
            (rawMetaSingletonState st fm.ptr) ∗ MallocngRuntime A tp ∗ stackFrame s0 224)) := by
  dsimp only
  unfold MallocngCoreStInflightA
  rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hwf
  have hinit : st.ctx.initDone = 1#32 := by
    rcases hwf.initDone_wf with hz | hone
    · obtain ⟨_, _, _, _, _, _, hf, _⟩ := hwf.initZero_wf hz
      rw [hf] at hfree
      cases hfree
    · exact hone
  obtain ⟨⟨hhead, hprev, hnext⟩, hprops, hwf', _, hrw, hpn, hmap⟩ :=
    fastPath1_singleton_trans hwf hfree
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaSingletonState st fm.ptr) at hwf'
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce hpadLen
  have hcells' := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawMetaSingletonState st fm.ptr).ctx hact huse hunmap hbounce hpadLen
  have hrest : rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx
      (rawMetaSingletonState st fm.ptr).ctx =
      rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx := rfl
  have hs : stackFrame s0 224 =
      memRegion (s0.sp - 224#64) 144 ∗ stackFrame s0 80 :=
    memRegion_split_sub s0.sp 224 144 80
  rw [hcells, raw_bump_ctx_cells, hinit, hhead, hrw, freeMeta_toBytes_eq_cells,
    hprev, hnext, hs]
  refine SepWP.bind_sepPost
    (raw_meta_initialized_singleton s0 fm.ptr hprops.1 hpc hrun hsp hcl)
    (F := rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx ∗
      (((rawAllocatorAddrs rawMpl).ctx + 24#64) ↦₆₄ st.ctx.availMeta) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 32#64) ↦₆₄ st.ctx.availMetaCount) ∗
      ((fm.ptr + 16#64) ↦ₛ List.replicate 24 0#8) ∗
      rawMetaCoreRest γ (rawAllocatorAddrs rawMpl) (rawMetaSingletonState st fm.ptr) ∗
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ memRegion (s0.sp - 224#64) 144)
    (by
      simp only [raw_meta_context_addr, rawMetaCoreRest, rawMetaSingletonState, ← hpn, ← hmap]
      sep_entail) ?_
  intro sf hpcf hrunf hp
  apply SepWP.done hpcf hrunf
  refine ⟨hp, ?_⟩
  dsimp only
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      s0.brkStart sf.brk liveCost peakCost (rawMetaSingletonState st fm.ptr) := by
    rwa [hp.2.2.2.2.1]
  rw [pure_sepConj_of_true hwfF, hcells', raw_bump_ctx_cells, hrest, raw_meta_zero_slot]
  simp only [raw_meta_context_addr, rawMetaSingletonState, hinit, rawMetaCoreRest]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
