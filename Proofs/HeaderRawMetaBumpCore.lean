module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyCore
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaHelpers1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact state transition for the existing bump slot, with no new page. -/
def rawMetaBumpState (st : MallocngSt) : MallocngSt :=
  { st with
    ctx := { st.ctx with
      availMeta := st.ctx.availMeta + 40#64
      availMetaCount := st.ctx.availMetaCount - 1#64 }
    bumpMetas := st.bumpMetas.tail
    reservedMetas := st.ctx.availMeta :: st.reservedMetas }

/-- Context cells unchanged by the bump allocation. -/
def rawBumpCtxRest (ctx : BitVec 64) (c : CtxFields) : SepProp :=
  (ctx ↦₆₄ c.secret) ∗ ((ctx + 12#64) ↦₃₂ c.mmapCounter) ∗
    ((ctx + 40#64) ↦₆₄ c.availMetaAreaCount) ∗ ((ctx + 48#64) ↦₆₄ c.metaAllocShift) ∗
    ((ctx + 56#64) ↦₆₄ c.metaAreaHead) ∗ ((ctx + 64#64) ↦₆₄ c.metaAreaTail) ∗
    ((ctx + 72#64) ↦₆₄ c.availMetaAreas) ∗ ((ctx + 80#64) ↦ₛ ctxMiddleBytes c) ∗
    ((ctx + 920#64) ↦₆₄ c.brk)

theorem raw_bump_ctx_cells (ctx : BitVec 64) (c : CtxFields) :
    CtxCells ctx c = ((ctx + 8#64) ↦₃₂ c.initDone) ∗
      ((ctx + 16#64) ↦₆₄ c.freeMetaHead) ∗ ((ctx + 24#64) ↦₆₄ c.availMeta) ∗
      ((ctx + 32#64) ↦₆₄ c.availMetaCount) ∗ rawBumpCtxRest ctx c := by
  unfold CtxCells rawBumpCtxRest
  sep_frame

theorem raw_bump_ctx_rest (ctx : BitVec 64) (st : MallocngSt) :
    rawBumpCtxRest ctx (rawMetaBumpState st).ctx = rawBumpCtxRest ctx st.ctx := rfl

theorem raw_meta_zero_slot (m : BitVec 64) :
    (m ↦ₛ List.replicate 40 0#8) =
      (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗
        ((m + 16#64) ↦ₛ List.replicate 24 0#8) := by
  rw [show (40 : Nat) = 8 + 32 by rfl, pointsToBytes_replicate_split,
    show (32 : Nat) = 8 + 24 by rfl, pointsToBytes_replicate_split]
  simp only [show List.replicate 8 0#8 = unpack64 0#64 by rfl,
    ← pointsTo64_eq_pointsToBytes, BitVec.add_assoc, BitVec.reduceAdd]

/-- Actual initialized bump allocation from the original core/runtime and
full caller scratch through RET, returning the completely resealed next
inflight core and the exact zeroed 40-byte reserved slot. Initialization,
free-head, slot ownership and every layout bound derive from original WF.
This branch has no syscall and no OOM outcome. -/
theorem raw_meta_bump_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hfree : st.freeMetas = []) (hcount : st.ctx.availMetaCount ≠ 0#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.readReg64 .x0 = st.ctx.availMeta ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => (st.ctx.availMeta ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A s0.brkStart sf.brk liveCost peakCost
            (rawMetaBumpState st) ∗ MallocngRuntime A tp ∗ stackFrame s0 224)) := by
  dsimp only
  unfold MallocngCoreStInflightA
  rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hwf
  have hinit : st.ctx.initDone = 1#32 := by
    rcases hwf.initDone_wf with hzero | hone
    · have hz : st.ctx.availMetaCount = 0#64 := by rw [(hwf.initZero_wf hzero).1]; rfl
      exact (hcount hz).elim
    · exact hone
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    have hd := hwf.free_bump_metas_wf.1
    simpa [hfree, CircularDllWf] using hd
  obtain ⟨_, hwf', hrw, hpn, hmap⟩ := fastPath2_bump_trans hwf hfree hcount
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaBumpState st) at hwf'
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce (by rw [hpad]; rfl)
  have hcells' := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx (rawMetaBumpState st).ctx
    hact huse hunmap hbounce (by change st.ctx.seqPad.length = 7; rw [hpad]; rfl)
  have hs : stackFrame s0 224 =
      memRegion (s0.sp - 224#64) 144 ∗ stackFrame s0 80 :=
    memRegion_split_sub s0.sp 224 144 80
  rw [hcells, raw_bump_ctx_cells, hinit, hhead, hrw, raw_meta_zero_slot, hs]
  refine SepWP.bind_sepPost
    (raw_meta_initialized_bump s0 st.ctx.availMeta st.ctx.availMetaCount 0#64 0#64
      hcount hpc hrun hsp hcl)
    (F := rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx ∗
      ((st.ctx.availMeta + 16#64) ↦ₛ List.replicate 24 0#8) ∗
      rawMetaCoreRest γ (rawAllocatorAddrs rawMpl) (rawMetaBumpState st) ∗
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ memRegion (s0.sp - 224#64) 144)
    (by
      simp only [raw_meta_context_addr, rawMetaCoreRest, rawMetaBumpState,
        ← hpn, ← hmap]
      sep_entail) ?_
  intro sf hpcf hrunf hp
  apply SepWP.done hpcf hrunf
  refine ⟨hp, ?_⟩
  dsimp only
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      s0.brkStart sf.brk liveCost peakCost (rawMetaBumpState st) := by
    rwa [hp.2.2.2.2.1]
  rw [pure_sepConj_of_true hwfF, hcells', raw_bump_ctx_cells, raw_bump_ctx_rest]
  simp only [raw_meta_context_addr, rawMetaBumpState, hinit, hhead, rawMetaCoreRest]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
