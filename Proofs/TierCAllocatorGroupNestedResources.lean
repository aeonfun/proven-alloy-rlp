module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Concrete nested publication preserves the lower active classes and every
existing per-class root bound. Only the consumed pending record and claimed
parent change ownership. -/
theorem tierCNestedGroupSt_fields (st : MallocngSt) (m mb : BitVec 64)
    (sc lastIdx pIdx : Nat) (pg : GroupDesc) (actB : BitVec 8) (bs : List (BitVec 8))
    (hpg : pg ∈ st.groups) :
    let after := tierCNestedGroupSt st m mb sc lastIdx pIdx pg actB bs
    after.metaAreas = st.metaAreas ∧ after.ctx.active.length = st.ctx.active.length ∧
    (∀ k, k < sc → ∀ hk1 : k < after.ctx.active.length, ∀ hk0 : k < st.ctx.active.length,
      after.ctx.active[k]'hk1 = st.ctx.active[k]'hk0) ∧
    Cost.GroupsGrpMono st.groups after.groups := by
  refine ⟨rfl, by simp [tierCNestedGroupSt], ?_, ?_⟩
  · intro k hk hk1 hk0
    have hk1' : k < (st.ctx.active.set sc m).length := by simpa using hk0
    have he : (st.ctx.active.set sc m)[k]'hk1' = st.ctx.active[k]'hk0 := by
      rw [List.getElem_set_ne (by omega : sc ≠ k)]
    simpa only [tierCNestedGroupSt] using he
  · intro U hOld
    exact tierCNestedGroupSt_group_bound st m mb sc lastIdx pIdx U pg actB bs hpg hOld

/-- The complete real nested return retains the original physical/RW/mapping
accounting and current cover, as required by the enclosing recursive caller.
No new physical or virtual allowance is introduced by the stores. -/
theorem tierCAllocatorVm_group_nested_resources [RlpTierCHeapPlaced]
    (sInit sOrig s : State) (staticIvs : List (BitVec 64 × Nat)) (inflight sc cnt req pSc pIdx : Nat) (γ : GhostName)
    (brkStart m : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (st : MallocngSt) (pg : GroupDesc) (F : SepProp)
    (hw : MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hv : ValidNestedCnt sc cnt)
    (hParent : pSc = sizeToClassUnits (cnt * sizeClass sc))
    (hpg : pg ∈ st.groups) (hpIdx : pIdx < pg.slots.length)
    (hClaim : pg.slots[pIdx]'hpIdx = .claimed) (hpgSc : pg.sc = pSc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hActive : ∀ ha : pSc < st.ctx.active.length, st.ctx.active[pSc]'ha = pg.metaPtr)
    (hpc : s.pc = tierCGroupNestedLoadPl26.base + 1772#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hw0 : s.readReg32 .x0 = BitVec.ofNat 32 pIdx)
    (hw25 : s.readReg32 .x25 = BitVec.ofNat 32 pSc)
    (hx26 : s.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses)
    (hx19 : s.readReg64 .x19 = m) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 cnt)
    (hConserve : physPlusRw s = physPlusRw sInit)
    (hCover : HeapRwCover sInit.mem s.mem (dynamicRootRegions st))
    (hMapped : ∀ a, (s.mem.perm a).mapped = true →
      MallocngInIntervals (staticIvs ++ dynamicRootRegions st) a) :
    SepWP (tierCGroupNestedLoadPC26.rebase tierCGroupNestedLoadPl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
        (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
        (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
        (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) ∗
       MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
       (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ F)
      (fun sf Q => ∃ off bs actB,
        let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
        let slotBs := replaceSlice bs (16 * off + 4) (unpack64 m ++ [actB])
        let after := tierCNestedGroupSt st m mb sc (cnt - 1) pIdx pg actB slotBs
        let cg := tierCNestedGroup m mb sc (cnt - 1) pg actB
        physPlusRw sf = physPlusRw sInit ∧
        HeapRwCover sInit.mem sf.mem (dynamicRootRegions after) ∧
        (∀ a, (sf.mem.perm a).mapped = true →
          MallocngInIntervals (staticIvs ++ dynamicRootRegions after) a) ∧
        MallocngMappedDelta 0 0 s.mem sf.mem ∧
        HeapRwUpgrade s.mem sf.mem (dynamicRootRegions st) ∧
        MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions after) s.mem sf.mem ∧
        Cost.GroupsGrpMono st.groups after.groups ∧
        after.metaAreas = st.metaAreas ∧ after.ctx.active.length = st.ctx.active.length ∧
        (∀ k, k < sc → ∀ hk1 : k < after.ctx.active.length, ∀ hk0 : k < st.ctx.active.length,
          after.ctx.active[k]'hk1 = st.ctx.active[k]'hk0) ∧
        (actB &&& 31#8).toNat = cnt - 1 ∧
        off ≤ (pg.stride - slotStride pSc) / 16 ∧ TierCNestedEnframeBytes pg pIdx off sc cnt bs ∧
        sf.sp = sOrig.sp ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .lr = sOrig.readReg64 .lr ∧
        (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29],
          sf.readReg64 r = sOrig.readReg64 r) ∧
        MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
        MallocngCountIvsWF b (dynamicRootRegions after) after ∧
        dynamicRootRegions after = dynamicRootRegions st ∧
        totalClaimedSlots after = totalClaimedSlots st ∧
        totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
        after.liveMap = st.liveMap ∧ after.reservedMetas = st.reservedMetas.tail ∧
        cg ∈ after.groups ∧ 0 < cg.slots.length ∧ req + 4 ≤ cg.stride ∧
        cg.slots[0]'(by simp [cg, tierCNestedGroup, newGroupSlots]) = .claimed ∧
        (Q ⊢ AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
          (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
          (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
          (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) ∗
         MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ F))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_group_nested_return sOrig s inflight sc cnt req pSc pIdx γ brkStart m b ivs st pg F
    hw hi hsc hReq hv hParent hpg hpIdx hClaim hpgSc hAct0 hRes hActive hpc hrun hsp hal
    hw0 hw25 hx26 hx19 hx20 hx21 hx22 hx23 hx24 hx28) ?_
  rintro sf Q _ _ ⟨off, bs, actB, hAct, hoff, hBytes, hspf, hpspf, hPerm, hPhys, hTail⟩
  let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
  let slotBs := replaceSlice bs (16 * off + 4) (unpack64 m ++ [actB])
  let after := tierCNestedGroupSt st m mb sc (cnt - 1) pIdx pg actB slotBs
  have hRoots : dynamicRootRegions after = dynamicRootRegions st :=
    tierCNestedGroupSt_roots st m mb sc (cnt - 1) pIdx pg actB slotBs hw.groups_nodup.1 hpg
  have hConserveF : physPlusRw sf = physPlusRw sInit := by
    unfold physPlusRw at hConserve ⊢
    rw [hPhys, rwBytes_congr (congrFun hPerm)]
    exact hConserve
  have hCoverF : HeapRwCover sInit.mem sf.mem (dynamicRootRegions after) := by
    intro a ha
    rw [hRoots]
    exact hCover a (by rw [← hPerm]; exact ha)
  have hMappedF : ∀ a, (sf.mem.perm a).mapped = true →
      MallocngInIntervals (staticIvs ++ dynamicRootRegions after) a := by
    intro a ha
    rw [hRoots]
    exact hMapped a (by rw [← hPerm]; exact ha)
  have hNoOrphan : MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions after) s.mem sf.mem := by
    intro a hm hs
    rcases hs with hNot | ⟨iv, hiv, ha⟩
    · rw [hPerm, hNot] at hm
      cases hm
    · exact ⟨iv, hRoots.symm ▸ hiv, ha⟩
  obtain ⟨hMeta, hActiveLen, hLower, hMono⟩ :=
    tierCNestedGroupSt_fields st m mb sc (cnt - 1) pIdx pg actB slotBs hpg
  exact ⟨off, bs, actB, hConserveF, hCoverF, hMappedF, VerifiedLibraries.Mallocng.Proofs.mappedDelta_of_perm_eq hPerm,
    heapRwUpgrade_of_perm s.mem sf.mem (dynamicRootRegions st) (congrFun hPerm), hNoOrphan,
    hMono, hMeta, hActiveLen, hLower, hAct, hoff, hBytes, hspf, hpspf, hPerm, hPhys, hTail⟩

end CaseStudies.AlloyRlp.Proofs
