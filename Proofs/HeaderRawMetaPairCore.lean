module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaSingletonCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

def rawMetaPairState (st : MallocngSt) (fm0 fm1 : FreeMetaDesc) : MallocngSt :=
  let fm1' : FreeMetaDesc := ⟨fm1.ptr, fm1.ptr, fm1.ptr⟩
  { st with
    ctx := { st.ctx with freeMetaHead := fm1.ptr }
    freeMetas := [fm1']
    reservedMetas := fm0.ptr :: st.reservedMetas
    byteVal := writeBytesToMap st.byteVal fm1.ptr fm1'.toBytes }

/-- Original core resources outside its RW byte map, context and auxv. -/
def rawMetaCoreExceptRw (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (st : MallocngSt) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗ (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗
    (A.aaReplaced ↦₃₂ 0#32) ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)

/-- Both neighbor pointers coincide in the two-node case. The actual
machine repairs their distinct prev/next cells, and the exact ByteMap
absorption theorem reseals the singleton remaining free list. -/
theorem raw_meta_pair_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (fm0 fm1 : FreeMetaDesc) (hfree : st.freeMetas = [fm0, fm1])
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
            (rawMetaPairState st fm0 fm1) ∗ MallocngRuntime A tp ∗ stackFrame s0 224)) := by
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
  obtain ⟨⟨hhead, hprev, hnext, hne⟩, hprops, _, hwf', _, hrw, habs, hpn, hmap⟩ :=
    fastPath1_pair_trans hwf hfree
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaPairState st fm0 fm1) at hwf'
  have hd := hwf.free_bump_metas_wf.1
  simp only [hfree, List.map_cons, List.map_nil] at hd
  have hl := hd.2.2.2 1 (by simp)
  have h1next : fm1.next = fm0.ptr := by simpa using hl.1
  have h1prev : fm1.prev = fm0.ptr := by simpa using hl.2
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce hpadLen
  have hcells' := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawMetaPairState st fm0 fm1).ctx hact huse hunmap hbounce hpadLen
  have hrest : rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx (rawMetaPairState st fm0 fm1).ctx =
      rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx := rfl
  let Rmid := ByteMap st.masterDom
    (fun a => (OwnedRwByte st a ∧ ¬ InRegion fm0.ptr 40 a) ∧ ¬ InRegion fm1.ptr 40 a) st.byteVal
  change ((fm1.ptr ↦ₛ (⟨fm1.ptr, fm1.ptr, fm1.ptr⟩ : FreeMetaDesc).toBytes) ∗ Rmid) =
    ByteMap (rawMetaPairState st fm0 fm1).masterDom (OwnedRwByte (rawMetaPairState st fm0 fm1))
      (rawMetaPairState st fm0 fm1).byteVal at habs
  have hs : stackFrame s0 224 =
      memRegion (s0.sp - 224#64) 144 ∗ stackFrame s0 80 :=
    memRegion_split_sub s0.sp 224 144 80
  rw [hcells, raw_bump_ctx_cells, hinit, hhead, hrw,
    freeMeta_toBytes_eq_cells fm0, freeMeta_toBytes_eq_cells fm1, hprev, hnext, h1prev, h1next, hs]
  refine SepWP.bind_sepPost
    (raw_meta_initialized_linked s0 fm0.ptr fm1.ptr fm1.ptr hprops.1 hne hpc hrun hsp hcl)
    (F := rawBumpCtxRest (rawAllocatorAddrs rawMpl).ctx st.ctx ∗
      (((rawAllocatorAddrs rawMpl).ctx + 24#64) ↦₆₄ st.ctx.availMeta) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 32#64) ↦₆₄ st.ctx.availMetaCount) ∗
      ((fm0.ptr + 16#64) ↦ₛ List.replicate 24 0#8) ∗
      ((fm1.ptr + 16#64) ↦ₛ List.replicate 24 0#8) ∗ Rmid ∗
      rawMetaCoreExceptRw γ (rawAllocatorAddrs rawMpl) (rawMetaPairState st fm0 fm1) ∗
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ memRegion (s0.sp - 224#64) 144)
    (by
      simp only [raw_meta_context_addr, rawMetaCoreExceptRw, rawMetaPairState, ← hpn, ← hmap]
      dsimp only [Rmid]
      sep_entail) ?_
  intro sf hpcf hrunf hp
  apply SepWP.done hpcf hrunf
  refine ⟨hp, ?_⟩
  dsimp only
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      s0.brkStart sf.brk liveCost peakCost (rawMetaPairState st fm0 fm1) := by
    rwa [hp.2.2.2.2.1]
  rw [pure_sepConj_of_true hwfF, hcells', raw_bump_ctx_cells, hrest, raw_meta_zero_slot, ← habs]
  rw [freeMeta_toBytes_eq_cells (⟨fm1.ptr, fm1.ptr, fm1.ptr⟩ : FreeMetaDesc)]
  simp only [raw_meta_context_addr, rawMetaPairState, hinit, rawMetaCoreExceptRw]
  dsimp only [Rmid]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
