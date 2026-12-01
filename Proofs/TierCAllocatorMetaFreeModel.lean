module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFastModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact successor for two-node circular free lists. -/
def tierCAllocatorMetaAfterPair (st : MallocngSt) (fm0 fm1 : FreeMetaDesc) : MallocngSt :=
  let fm1' : FreeMetaDesc := { ptr := fm1.ptr, prev := fm1.ptr, next := fm1.ptr }
  { st with
    ctx := { st.ctx with freeMetaHead := fm1.ptr }
    freeMetas := [fm1']
    reservedMetas := fm0.ptr :: st.reservedMetas
    byteVal := writeBytesToMap st.byteVal fm1.ptr fm1'.toBytes }

/-- Metadata reservation preserves exact current intervals and user counts. -/
theorem tierCAllocatorMetaAfterPair_counts {st : MallocngSt} {fm0 fm1 : FreeMetaDesc}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hi : MallocngCountIvsWF b ivs st) :
    MallocngCountIvsWF b ivs (tierCAllocatorMetaAfterPair st fm0 fm1) := by
  exact hi

/-- Original two-node free-list pop through full RET, over the entire
concrete core and byte-map transition. All neighboring slot bytes, protected
pages, mapping tokens, live authority and unrelated allocations are retained. -/
theorem tierCAllocatorVm_meta_pair_model [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (fm0 fm1 : FreeMetaDesc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = [fm0, fm1])
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.readReg64 .x0 = fm0.ptr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ (fm0.ptr ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterPair st fm0 fm1))) := by
  dsimp only
  have hlock : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__malloc_lock" = nestedMpl.ρ "__malloc_lock" := rfl
  have hreplaced : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__malloc_replaced" = nestedMpl.ρ "__malloc_replaced" := rfl
  have haligned : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__aligned_alloc_replaced" = nestedMpl.ρ "__aligned_alloc_replaced" := rfl
  have hlibc : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__libc" = nestedMpl.ρ "__libc" := rfl
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterPair st fm0 fm1
  obtain ⟨⟨hhead, hprev, hnext, hne⟩, hslot, _, hwAfter, hgroups, hrw, habsorb, hpn, hmap⟩ :=
    fastPath1_pair_trans hw hfree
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
    change ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal = _ at hpn
    rw [hpn]
    rfl
  change _ = ByteMap after.masterDom (OwnedRwByte after) after.byteVal at habsorb
  rw [hpostCore]
  unfold MallocngCoreStInflightA
  rw [pure_sepConj_of_true hwA, hctx, hrw, ← habsorb]
  simp only [freeMeta_toBytes_eq_cells, zero40_eq_cells]
  have hcall := tierCAllocatorVm_meta_fast_nonsingleton_links s0 1#32 fm0.ptr
    fm1.ptr fm1.ptr fm1.next fm1.prev
    (by decide) hslot.1 hne hpc hrun hsp hcl
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, hinit, hhead, hprev, hnext]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, after, tierCAllocatorMetaAfterPair,
      ctxMiddleBytes, hinit, hlock, hreplaced, haligned, hlibc]
    simp only [FreeMetaDesc.toBytes, List.append_assoc, pointsToBytes_append,
      unpack64_length, ← pointsTo64_eq_pointsToBytes, addr_norm]
    sep_entail

/-- Exact successor for longer circular free lists. -/
def tierCAllocatorMetaAfterLong (st : MallocngSt) (fm0 fm1 fmLast : FreeMetaDesc) (mid : List FreeMetaDesc) : MallocngSt :=
  let fm1' : FreeMetaDesc := { fm1 with prev := fmLast.ptr }
  let fmLast' : FreeMetaDesc := { fmLast with next := fm1.ptr }
  { st with
    ctx := { st.ctx with freeMetaHead := fm1.ptr }
    freeMetas := fm1' :: (mid ++ [fmLast'])
    reservedMetas := fm0.ptr :: st.reservedMetas
    byteVal := writeBytesToMap (writeBytesToMap st.byteVal fmLast.ptr fmLast'.toBytes)
      fm1.ptr fm1'.toBytes }

/-- Metadata reservation preserves exact current intervals and user counts. -/
theorem tierCAllocatorMetaAfterLong_counts {st : MallocngSt} {fm0 fm1 fmLast : FreeMetaDesc}
    {mid : List FreeMetaDesc} {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hi : MallocngCountIvsWF b ivs st) :
    MallocngCountIvsWF b ivs (tierCAllocatorMetaAfterLong st fm0 fm1 fmLast mid) := by
  exact hi

/-- Original arbitrary longer free-list pop through full RET, over the entire
concrete core and byte-map transition. All neighboring slot bytes, protected
pages, mapping tokens, live authority and unrelated allocations are retained. -/
theorem tierCAllocatorVm_meta_long_model [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (fm0 fm1 fmLast : FreeMetaDesc) (mid : List FreeMetaDesc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = fm0 :: fm1 :: (mid ++ [fmLast]))
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.readReg64 .x0 = fm0.ptr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ (fm0.ptr ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterLong st fm0 fm1 fmLast mid))) := by
  dsimp only
  have hlock : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__malloc_lock" = nestedMpl.ρ "__malloc_lock" := rfl
  have hreplaced : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__malloc_replaced" = nestedMpl.ρ "__malloc_replaced" := rfl
  have haligned : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__aligned_alloc_replaced" = nestedMpl.ρ "__aligned_alloc_replaced" := rfl
  have hlibc : (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)).ρ
      "__libc" = nestedMpl.ρ "__libc" := rfl
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterLong st fm0 fm1 fmLast mid
  obtain ⟨⟨hhead, hprev, hnext, hne⟩, hslot, _, _, hwAfter, hgroups, hrw, habsorb, hpn, hmap⟩ :=
    fastPath1_ge3_trans hw hfree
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
    change ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal = _ at hpn
    rw [hpn]
    rfl
  change _ = ByteMap after.masterDom (OwnedRwByte after) after.byteVal at habsorb
  rw [hpostCore]
  unfold MallocngCoreStInflightA
  rw [pure_sepConj_of_true hwA, hctx, hrw, ← habsorb]
  simp only [freeMeta_toBytes_eq_cells, zero40_eq_cells]
  have hcall := tierCAllocatorVm_meta_fast_nonsingleton_links s0 1#32 fm0.ptr
    fmLast.ptr fm1.ptr fmLast.next fm1.prev
    (by decide) hslot.1 hne hpc hrun hsp hcl
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, hinit, hhead, hprev, hnext]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, after, tierCAllocatorMetaAfterLong,
      ctxMiddleBytes, hinit, hlock, hreplaced, haligned, hlibc]
    simp only [FreeMetaDesc.toBytes, List.append_assoc, pointsToBytes_append,
      unpack64_length, ← pointsTo64_eq_pointsToBytes, addr_norm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
