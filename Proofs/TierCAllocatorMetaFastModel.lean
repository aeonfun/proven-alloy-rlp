module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFast
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaRebuild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact concrete successor of the original bump-slot allocation. -/
def tierCAllocatorMetaAfterBump (st : MallocngSt) : MallocngSt :=
  { st with
    ctx := { st.ctx with
      availMeta := st.ctx.availMeta + 40#64
      availMetaCount := st.ctx.availMetaCount - 1#64 }
    bumpMetas := st.bumpMetas.tail
    reservedMetas := st.ctx.availMeta :: st.reservedMetas }

/-- Reserving a bump slot preserves the exact dynamic intervals and budget
counts; metadata inflight slots do not create user allocations. -/
theorem tierCAllocatorMetaAfterBump_counts {st : MallocngSt}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hi : MallocngCountIvsWF b ivs st) :
    MallocngCountIvsWF b ivs (tierCAllocatorMetaAfterBump st) := by
  exact hi

/-- Original entry through RET on the bump path, now over the full concrete
core. The actual context writes and cleared links rebuild the exact successor
WF/core and return all forty zero bytes, with every other resource framed.
This allocation-free path needs no allocator or physical-reserve premise. -/
theorem tierCAllocatorVm_meta_bump_model [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = [])
    (hcount : st.ctx.availMetaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.readReg64 .x0 = st.ctx.availMeta ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ (st.ctx.availMeta ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterBump st))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterBump st
  obtain ⟨hslot, hwAfter, hrw, hpn, hmap⟩ := fastPath2_bump_trans hw hfree hcount
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  have hwAfterA : MallocngWFInflight (inflight + 1) A.base brkStart s0.brk
      liveCost peakCost after := hwAfter
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwAfterA.ctx_lens.1 hwAfterA.ctx_lens.2.1
    hwAfterA.ctx_lens.2.2.1 hwAfterA.ctx_lens.2.2.2.1
    (by rw [hwAfterA.ctx_lens.2.2.2.2.1]; rfl)
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    have hh := hw.free_bump_metas_wf.1
    simpa only [hfree, List.map_nil, CircularDllWf] using hh
  have hpostCore : MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk
      liveCost peakCost after =
      MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx after.ctx ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwAfterA, hctxAfter]
    rfl
  rw [hpostCore]
  unfold MallocngCoreStInflightA
  rw [pure_sepConj_of_true hwA, hctx, hrw, zero40_eq_cells]
  have hcall := tierCAllocatorVm_meta_fast_bump s0 1#32 st.ctx.availMeta
    st.ctx.availMetaCount 0#64 0#64 (by decide) hcount hpc hrun hsp hcl
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, hinit, hhead]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, after, tierCAllocatorMetaAfterBump,
      ctxMiddleBytes, hinit, hhead]
    sep_entail

/-- Exact successor when the last free-list slot is reserved. -/
def tierCAllocatorMetaAfterSingleton (st : MallocngSt) (fm : FreeMetaDesc) : MallocngSt :=
  { st with
    ctx := { st.ctx with freeMetaHead := 0#64 }
    freeMetas := []
    reservedMetas := fm.ptr :: st.reservedMetas }

/-- Popping the last free metadata slot preserves current intervals/counts. -/
theorem tierCAllocatorMetaAfterSingleton_counts {st : MallocngSt} {fm : FreeMetaDesc}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hi : MallocngCountIvsWF b ivs st) :
    MallocngCountIvsWF b ivs (tierCAllocatorMetaAfterSingleton st fm) := by
  exact hi

/-- Original singleton free-list entry through full RET over the concrete
core. Full WF supplies both circular links and the nonnull slot; all forty
bytes are returned zero, with no additional resource or allocator premise. -/
theorem tierCAllocatorVm_meta_singleton_model [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (fm : FreeMetaDesc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = [fm])
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.readReg64 .x0 = fm.ptr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ (fm.ptr ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterSingleton st fm))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterSingleton st fm
  obtain ⟨⟨hhead, hprev, hnext⟩, hslot, hwAfter, hgroups, hrw, hpn, hmap⟩ :=
    fastPath1_singleton_trans hw hfree
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  have hwAfterA : MallocngWFInflight (inflight + 1) A.base brkStart s0.brk
      liveCost peakCost after := hwAfter
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwAfterA.ctx_lens.1 hwAfterA.ctx_lens.2.1
    hwAfterA.ctx_lens.2.2.1 hwAfterA.ctx_lens.2.2.2.1
    (by rw [hwAfterA.ctx_lens.2.2.2.2.1]; rfl)
  have hpostCore : MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk
      liveCost peakCost after =
      MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx after.ctx ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwAfterA, hctxAfter]
    rfl
  rw [hpostCore]
  unfold MallocngCoreStInflightA
  rw [pure_sepConj_of_true hwA, hctx, hrw, freeMeta_toBytes_eq_cells, zero40_eq_cells]
  have hcall := tierCAllocatorVm_meta_fast_singleton s0 1#32 fm.ptr fm.ptr
    (by decide) hslot.1 hpc hrun hsp hcl
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, hinit, hhead, hprev, hnext]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, after, tierCAllocatorMetaAfterSingleton,
      ctxMiddleBytes, hinit]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
