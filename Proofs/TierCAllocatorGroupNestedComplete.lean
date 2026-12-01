module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedBytes
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPublish
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual nested enframe/publication/initial claim/all restores/full RET over
complete current concrete ownership, with the original reviewed CountIvs
restored at the same budget. The recursive parent is an actual claimed slot. -/
theorem tierCAllocatorVm_group_nested_complete [RlpTierCHeapPlaced]
    (sOrig s : State) (inflight sc cnt req pSc pIdx : Nat) (γ : GhostName)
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
    (hpc : s.pc = tierCGroupOffPl26.base + 1936#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 pIdx)
    (hx3 : s.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4))
    (hw5 : s.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4))
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 pg.stride) (hx7 : s.readReg64 .x7 = pg.metaPtr)
    (hx19 : s.readReg64 .x19 = m) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 cnt) :
    SepWP (tierCGroupOffPC26.rebase tierCGroupOffPl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
        (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
        (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
        (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) ∗
       MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
       (m ↦ₛ List.replicate 40 0#8) ∗ F)
      (fun sf Q => ∃ off bs actB,
        let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
        let slotBs := replaceSlice bs (16 * off + 4) (unpack64 m ++ [actB])
        let after := tierCNestedGroupSt st m mb sc (cnt - 1) pIdx pg actB slotBs
        let cg := tierCNestedGroup m mb sc (cnt - 1) pg actB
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
         MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗ F))
      (fun _ => ⌜False⌝) := by
  obtain ⟨_, _, hlt, h24, hNeed, _⟩ := nestedParentSc_spec hsc hv
  rw [← hParent] at hlt h24 hNeed
  have hNeedRaw : cnt * slotStride sc + 12 ≤ slotStride pSc - 4 := hNeed
  have hNeedStr : 12 + cnt * slotStride sc ≤ slotStride pSc - 4 := by omega
  have hcnt2 := hv.1
  have hcnt32 := hv.2.1
  have hStrideLo := (slotStride_bounds_48 hsc).1
  have hStrideHi : slotStride sc ≤ 2032 := by
    have := hv.2.2.1
    have := Nat.mul_le_mul_right (slotStride sc) hcnt2
    omega
  obtain ⟨hIdx31, _, _, _, _, hpStrLo, hpStrDiv, hStrLe, hStrHi, hStrDiv,
    hEndStor, hpStNat, hpEnNat, hpSbNat, hpStorNat, hMemHi, hSbEnd,
    hbsLen, hbs0, hbsEnd, PgRest, hBmSplit, hPgResid⟩ :=
    claimed_parent_extract hw hpg hpIdx hClaim hpgSc h24
  let slotBase := pg.slotStart pIdx - 4#64
  let bs := readBytesFromMap st.byteVal slotBase (pg.stride + 1)
  have ha : sc < st.ctx.active.length := by rw [hw.ctx_lens.1]; exact hsc
  have hu : sc < st.ctx.usageByClass.length := by rw [hw.ctx_lens.2.1]; exact hsc
  obtain ⟨CtxRest, hCtxSp, hCtxFold⟩ := ctx_split_fields tierCEnframeStoreAddrs.ctx st.ctx
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
  let Saved := AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
    (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
    (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
    (sOrig.readReg64 .x27) (sOrig.readReg64 .x28)
  let RestCore := ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st
  let MHead := (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ 0#64) ∗
    ((m + 24#64) ↦₃₂ 0#32) ∗ ((m + 28#64) ↦₃₂ 0#32)
  let EnF := Saved ∗ MHead ∗ PgRest ∗
    ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((tierCEnframeStoreAddrs.ctx + 80#64) ↦₆₄* st.ctx.active) ∗
    ((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗
    ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
    ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest ∗ RestCore ∗ F
  apply SepWP.weaken_pre (P' := (pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs) ∗
    ((m + 32#64) ↦₆₄ 0#64) ∗ EnF)
    (Entails.of_eq (by
      rw [coreSt_eq_parts hw, hCtxSp, hBmSplit, split_rep40_zero]
      dsimp only [EnF, Saved, MHead, RestCore, slotBase, bs]
      ac_rfl))
  refine SepWP.seq (tierCAllocatorVm_group_nested_enframe s m pSc pIdx sc cnt pg bs EnF
    hIdx31 hpStrLo hStrLe hStrHi hpStrDiv hStrDiv (by omega) hcnt2 hcnt32 hStrideLo hStrideHi
    hNeedStr hbsLen hbs0 hbsEnd hpc hrun hx1 hx3 hw5 hx6 hx7 hx19 hx20 hx24) ?_
  rintro sm Qm hpcm hrunm ⟨_, hspm, halm, hpspm, hpermm, hphysm, h1m, h2m, hrm,
    off, bsf, hoff, h0m, hbytes, hQm⟩
  refine SepWP.weaken_pre hQm ?_
  let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
  have hFit : 16 * off + 16 + cnt * slotStride sc ≤ pg.stride := by omega
  obtain ⟨hNoWrap, _, hSbMb16, hSbMb4, hMbLo, hMbAl, hMbEnd, hOffUnits, hCapLe⟩ :=
    enframe_geom_bounds pg pSc pIdx off sc cnt hpStNat hpEnNat hpSbNat hpStorNat hMemHi
      hpStrLo hStrLe hStrHi hEndStor hoff hNeed
  obtain ⟨ActRest, hActSp, hActFold⟩ := words64_focus_set (tierCEnframeStoreAddrs.ctx + 80#64) st.ctx.active sc ha
  obtain ⟨UseRest, hUseSp, hUseFold⟩ := words64_focus_set (tierCEnframeStoreAddrs.ctx + 464#64) st.ctx.usageByClass sc hu
  have hHdrFit : (16 * off + 4) + 9 ≤ bsf.length := by rw [hbytes.length]; omega
  obtain ⟨mb0, b8Old, hSlotHdrSp⟩ := split_slot_hdr9 slotBase bsf hHdrFit
  rw [hSbMb4] at hSlotHdrSp
  let Resid := ByteMap st.masterDom (fun a => OwnedRwByte st a ∧
    ¬ InRegion slotBase (pg.stride + 1) a) st.byteVal
  let PubF := ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗ ActRest ∗ UseRest ∗
    ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
    ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest ∗
    (slotBase ↦ₛ bsf.take (16 * off + 4)) ∗
    ((slotBase + BitVec.ofNat 64 (16 * off + 4 + 9)) ↦ₛ bsf.drop (16 * off + 4 + 9)) ∗
    Resid ∗ RestCore ∗ F
  have hreg : ∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x28], sm.readReg64 r = s.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hrm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcnt : cnt - 1 + 1 = cnt := by omega
  have hPre := tierCAllocatorVm_group_publish sOrig.sp (sOrig.readReg64 .lr) m mb
    (st.ctx.usageByClass[sc]'hu) 0#64 mb0 0#32 0#32 b8Old
    (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
    (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
    (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) (sOrig.readReg64 .x29)
    sc (cnt - 1) (cnt - 1) 0 (some pg.metaPtr) (slotStride pg.sc - 4) false PubF (fun _ => ⌜False⌝)
    hsc (by omega) (Nat.le_refl _) hpcm hrunm (hspm.trans hsp) (halm.trans hal)
    ((hreg .x22 (by simp)).trans hx22) ((hreg .x23 (by simp)).trans hx23)
    ((hreg .x21 (by simp)).trans hx21) ((hreg .x19 (by simp)).trans hx19)
    h0m h1m h2m (by rw [hcnt]; exact (hreg .x28 (by simp)).trans hx28)
  apply SepWP.weaken_pre (P' :=
    ((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗
    ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ st.ctx.usageByClass[sc]'hu) ∗
    (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ 0#64) ∗
    ((m + 24#64) ↦₃₂ 0#32) ∗ ((m + 28#64) ↦₃₂ 0#32) ∗
    ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 0 <<< 12)) ∗
    (mb ↦₆₄ mb0) ∗ ((mb + 8#64) ↦₈ b8Old) ∗ Saved ∗ PubF)
    (Entails.of_eq (by
      dsimp only [EnF, PubF, Saved, MHead, Resid, mb]
      rw [hActSp, hAct0 ha, hUseSp, hSlotHdrSp, ← hPgResid]
      ac_rfl))
  simp only [Saved, AllocSlotSaved12, sepConj_assoc]
  refine SepWP.mono hPre ?_
  rintro sf Qf _ _ ⟨_, hspf, _, hpspf, hpermf, hphysf, _, h0f, h19f, h20f, h21f, h22f, h23f,
    h24f, h25f, h26f, h27f, h28f, h29f, hlrf, actB, hActB, hQf⟩
  let slotBs := replaceSlice bsf (16 * off + 4) (unpack64 m ++ [actB])
  let after := tierCNestedGroupSt st m mb sc (cnt - 1) pIdx pg actB slotBs
  let cg := tierCNestedGroup m mb sc (cnt - 1) pg actB
  obtain ⟨hlBs, hzStart, hzEnd, hz4, htag, hu16, hm0, hm8, hzCgEnd, hzCgHdr⟩ :=
    tierCNestedEnframeBytes_published st.byteVal pg pIdx off sc cnt m actB bsf hbytes hcnt2 hFit hStrHi
  obtain ⟨hwf, hcost, hcount, hLive, _, hcgMem, hcgLen, hcgClaim, _, hbundle⟩ :=
    tierCNestedGroupSt_bundle (γ := γ) (mb := mb) (lastIdx := cnt - 1) (actB := actB) (slotBs' := slotBs) hw hsc ha (by rw [hw.ctx_lens.2.2.2.2.2]; exact hsc) hu
      (hAct0 ha) hRes hpg hpIdx hClaim (hpgSc ▸ h24) (by omega)
      (by omega) (by omega) (by rw [hActB]; exact Nat.le_refl _) (by rw [hActB]; omega)
      hMbLo hMbAl (hpgSc ▸ hMbEnd) hOffUnits (by rw [hcnt, hpgSc]; exact hCapLe)
      hlBs hzStart hzEnd hz4 htag hu16 hm0 hm8 (by simpa only [hcnt] using hzCgEnd)
      (by simpa only [hcnt] using hzCgHdr)
  have hbrk : sf.brk = s.brk := hpspf.2.1.trans hpspm.2.1
  have hIvs := tierCNestedGroupSt_countIvs (m := m) (mb := mb) (sc := sc) (lastIdx := cnt - 1)
    (actB := actB) (bs := slotBs) hi hw.groups_nodup.1 hpg hpIdx hClaim (by rw [hActB]; exact Nat.le_refl _)
  have hRoots := tierCNestedGroupSt_roots st m mb sc (cnt - 1) pIdx pg actB slotBs hw.groups_nodup.1 hpg
  have hClaims := (tierCNestedGroupSt_accounting st m mb sc (cnt - 1) pIdx pg actB slotBs
    hw.groups_nodup.1 hpg hpIdx hClaim (by rw [hActB]; exact Nat.le_refl _)).1
  refine ⟨off, bsf, actB, hActB, hoff, hbytes, hspf, hpspm.trans hpspf, hpermf.trans hpermm,
    hphysf.trans hphysm, h0f, hlrf, ?_, hbrk.symm ▸ hwf, hIvs, hRoots, hClaims,
    hcost, hcount, hLive, rfl, hcgMem, hcgLen, ?_, hcgClaim, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hCap : req + 4 ≤ slotStride sc := by
      change req ≤ slotStride sc - 4 at hReq
      omega
    simpa [cg, tierCNestedGroup, GroupDesc.stride] using hCap
  · have hget : st.ctx.usageByClass.getD sc 0#64 = st.ctx.usageByClass[sc]'hu := by
      simp [List.getD, List.getElem?_eq_getElem hu]
    have hCtx : (((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
        (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗ ActRest) ∗
        (((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄
          (st.ctx.usageByClass[sc]'hu + BitVec.ofNat 64 cnt)) ∗ UseRest) ∗
        ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
        ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
        ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest) =
        (tierCEnframeStoreAddrs.ctx ↦ₛ after.ctx.toBytes) := by
      rw [hActFold, hUseFold]
      simpa only [after, tierCNestedGroupSt, tierCNestedGroup, GroupDesc.cnt, hcnt, hget] using
        hCtxFold st.ctx.mmapCounter (st.ctx.active.set sc m)
          (st.ctx.usageByClass.set sc (st.ctx.usageByClass[sc]'hu + BitVec.ofNat 64 cnt))
          st.ctx.unmapSeq st.ctx.bounces st.ctx.seq
          (by simp [hw.ctx_lens.1]) (by simp [hw.ctx_lens.2.1]) hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    have hcg : cg = _ := show cg =
      { metaPtr := m, prev := m, next := m, mem := mb,
        availMask := ((2#32 <<< BitVec.ofNat 32 (cnt - 1)) - 1#32) - 1#32,
        freedMask := (2#32 <<< BitVec.ofNat 32 (cnt - 1)) + ~~~((2#32 <<< BitVec.ofNat 32 (cnt - 1)) - 1#32),
        lastIdx := cnt - 1, sc := sc, maplen := 0, activeByte := actB,
        parentMeta := some pg.metaPtr, nestedCap := slotStride pg.sc - 4,
        slots := newGroupSlots (cnt - 1) (cnt - 1), freshZero := false } from by
      dsimp only [cg, tierCNestedGroup]; rw [hActB]
    dsimp only at hQf
    rw [← hcg] at hQf
    have hHdr : ((mb ↦₆₄ m) ∗ ((mb + 8#64) ↦₈ actB) ∗
        (slotBase ↦ₛ bsf.take (16 * off + 4)) ∗
        ((slotBase + BitVec.ofNat 64 (16 * off + 4 + 9)) ↦ₛ bsf.drop (16 * off + 4 + 9))) =
        (slotBase ↦ₛ slotBs) := by
      have hh := fold_slot_hdr9 slotBase bsf hHdrFit m actB
      rwa [hSbMb4] at hh
    refine Entails.trans (Entails.of_eq hQf) ?_
    have hBundleF := sepConj_mono_left hbundle (Q := Saved ∗ F)
    rw [hbrk]
    refine Entails.trans ?_ (Entails.trans hBundleF (by dsimp only [Saved, AllocSlotSaved12]; sep_entail))
    dsimp only [PubF, RestCore, Saved, AllocSlotSaved12, Resid, slotBase] at *
    rw [← hCtx, ← hHdr]
    unfold MallocngCoreFixedA
    rw [hcnt]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
