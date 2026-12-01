module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaPairCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

def rawMetaLinkedState (st : MallocngSt) (fm0 fm1 last : FreeMetaDesc)
    (mid : List FreeMetaDesc) : MallocngSt :=
  let fm1' : FreeMetaDesc := {fm1 with prev := last.ptr}
  let last' : FreeMetaDesc := {last with next := fm1.ptr}
  { st with
    ctx := { st.ctx with freeMetaHead := fm1.ptr }
    freeMetas := fm1' :: (mid ++ [last'])
    reservedMetas := fm0.ptr :: st.reservedMetas
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal last.ptr last'.toBytes) fm1.ptr fm1'.toBytes }

/-- The actual prev cell of the second element of any circular list. -/
theorem raw_dll_second_prev {head p0 prev0 next0 p1 prev1 next1 : BitVec 64}
    {tl : List (BitVec 64 × BitVec 64 × BitVec 64)}
    (h : CircularDllWf head ((p0, prev0, next0) :: (p1, prev1, next1) :: tl)) : prev1 = p0 := by
  have hl := h.2.2.2 1 (by simp)
  have hm : (1 + ((p0, prev0, next0) :: (p1, prev1, next1) :: tl).length - 1) %
      ((p0, prev0, next0) :: (p1, prev1, next1) :: tl).length = 0 := by
    rw [show 1 + ((p0, prev0, next0) :: (p1, prev1, next1) :: tl).length - 1 =
      ((p0, prev0, next0) :: (p1, prev1, next1) :: tl).length by omega, Nat.mod_self]
  simpa only [hm, List.getElem_cons_succ, List.getElem_cons_zero] using hl.2

theorem raw_dll_last_next {head p0 prev0 next0 p1 prev1 next1 lp lprev lnext : BitVec 64}
    {mid : List (BitVec 64 × BitVec 64 × BitVec 64)}
    (h : CircularDllWf head ((p0, prev0, next0) :: (p1, prev1, next1) ::
      (mid ++ [(lp, lprev, lnext)]))) : lnext = p0 := by
  have hl := h.2.2.2 (mid.length + 2) (by simp)
  have hm : (mid.length + 2 + 1) %
      ((p0, prev0, next0) :: (p1, prev1, next1) :: (mid ++ [(lp, lprev, lnext)])).length = 0 := by
    rw [show mid.length + 2 + 1 =
      ((p0, prev0, next0) :: (p1, prev1, next1) :: (mid ++ [(lp, lprev, lnext)])).length by
        simp, Nat.mod_self]
  simpa only [hm, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.add_sub_cancel, List.getElem_append_right (Nat.le_refl mid.length),
    Nat.sub_self] using hl.1

/-- Full initialized linked-list metadata allocation from original core
ownership through RET and resealing. Arbitrarily many middle nodes remain
in the exact ByteMap frame; both modified neighbors are reabsorbed with
the original proved state transition. -/
theorem raw_meta_linked_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (fm0 fm1 last : FreeMetaDesc) (mid : List FreeMetaDesc)
    (hfree : st.freeMetas = fm0 :: fm1 :: (mid ++ [last]))
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.readReg64 .x0 = fm0.ptr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => (fm0.ptr ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A s0.brkStart sf.brk liveCost peakCost
            (rawMetaLinkedState st fm0 fm1 last mid) ∗ MallocngRuntime A tp ∗ stackFrame s0 224)) := by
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
  obtain ⟨⟨hhead, hprev, hnext, hne⟩, hprops, _, _, hwf', _, hrw, habs, hpn, hmap⟩ :=
    fastPath1_ge3_trans hwf hfree
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaLinkedState st fm0 fm1 last mid) at hwf'
  have hd := hwf.free_bump_metas_wf.1
  simp only [hfree, List.map_cons, List.map_append, List.map_nil] at hd
  have h1prev : fm1.prev = fm0.ptr := raw_dll_second_prev hd
  have hlastnext : last.next = fm0.ptr := raw_dll_last_next hd
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce hpadLen
  have hcells' := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawMetaLinkedState st fm0 fm1 last mid).ctx hact huse hunmap hbounce hpadLen
  have hrest : rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx (rawMetaLinkedState st fm0 fm1 last mid).ctx =
      rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx := rfl
  let Rmid := ByteMap st.masterDom
    (fun a => ((OwnedRwByte st a ∧ ¬ InRegion fm0.ptr 40 a) ∧ ¬ InRegion last.ptr 40 a) ∧
      ¬ InRegion fm1.ptr 40 a) st.byteVal
  change ((fm1.ptr ↦ₛ ({fm1 with prev := last.ptr} : FreeMetaDesc).toBytes) ∗
      (last.ptr ↦ₛ ({last with next := fm1.ptr} : FreeMetaDesc).toBytes) ∗ Rmid) =
    ByteMap (rawMetaLinkedState st fm0 fm1 last mid).masterDom
      (OwnedRwByte (rawMetaLinkedState st fm0 fm1 last mid))
      (rawMetaLinkedState st fm0 fm1 last mid).byteVal at habs
  have hs : stackFrame s0 224 =
      memRegion (s0.sp - 224#64) 144 ∗ stackFrame s0 80 :=
    memRegion_split_sub s0.sp 224 144 80
  rw [hcells, raw_bump_ctx_cells, hinit, hhead, hrw,
    freeMeta_toBytes_eq_cells fm0, freeMeta_toBytes_eq_cells last, freeMeta_toBytes_eq_cells fm1,
    hprev, hnext, h1prev, hlastnext, hs]
  refine SepWP.bind_sepPost
    (raw_meta_initialized_linked s0 fm0.ptr last.ptr fm1.ptr hprops.1 hne hpc hrun hsp hcl)
    (F := rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx ∗
      (((rawAllocatorAddrs rawMpl).ctx + 24#64) ↦₆₄ st.ctx.availMeta) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 32#64) ↦₆₄ st.ctx.availMetaCount) ∗
      ((fm0.ptr + 16#64) ↦ₛ List.replicate 24 0#8) ∗
      ((fm1.ptr + 8#64) ↦₆₄ fm1.next) ∗ ((fm1.ptr + 16#64) ↦ₛ List.replicate 24 0#8) ∗
      (last.ptr ↦₆₄ last.prev) ∗ ((last.ptr + 16#64) ↦ₛ List.replicate 24 0#8) ∗ Rmid ∗
      rawMetaCoreExceptRw γ (rawAllocatorAddrs rawMpl) (rawMetaLinkedState st fm0 fm1 last mid) ∗
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ memRegion (s0.sp - 224#64) 144)
    (by
      simp only [raw_meta_context_addr, rawMetaCoreExceptRw, rawMetaLinkedState, ← hpn, ← hmap]
      dsimp only [Rmid]
      sep_entail) ?_
  intro sf hpcf hrunf hp
  apply SepWP.done hpcf hrunf
  refine ⟨hp, ?_⟩
  dsimp only
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      s0.brkStart sf.brk liveCost peakCost (rawMetaLinkedState st fm0 fm1 last mid) := by
    rwa [hp.2.2.2.2.1]
  rw [pure_sepConj_of_true hwfF, hcells', raw_bump_ctx_cells, hrest, raw_meta_zero_slot, ← habs,
    freeMeta_toBytes_eq_cells ({fm1 with prev := last.ptr} : FreeMetaDesc),
    freeMeta_toBytes_eq_cells ({last with next := fm1.ptr} : FreeMetaDesc)]
  simp only [raw_meta_context_addr, rawMetaLinkedState, hinit, rawMetaCoreExceptRw]
  dsimp only [Rmid]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
