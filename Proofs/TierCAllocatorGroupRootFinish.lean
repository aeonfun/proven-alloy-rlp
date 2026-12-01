module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPublish
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootModel
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Real post-mmap root path through publication, initial slot claim, active
head installation, all saved-register loads and RET, over the complete current
concrete heap. The actual zero mapping and returned metadata are absorbed;
permissions and physical capacity are exactly preserved by every store. -/
theorem tierCAllocatorVm_group_root_finish [RlpTierCHeapPlaced]
    (sOrig s : State) (inflight sc cnt maplen : Nat) (γ : GhostName)
    (brkStart m mb : BitVec 64) (liveCost peakCost : Nat) (st : MallocngSt) (F : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hsc : sc < 48) (hscPos : 0 < sc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hOk : RootMmapParamsOk sc cnt (maplen * 4096))
    (hMbLo : 4096 ≤ mb.toNat) (hMbAl : mb.toNat % 4096 = 0)
    (hMbHi : mb.toNat + maplen * 4096 ≤ 2^48)
    (hDisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions mb (maplen * 4096) r.1 r.2)
    (hpc : s.pc = tierCGroupInitPl26.base + 1112#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hx0 : s.readReg64 .x0 = mb) (hx19 : s.readReg64 .x19 = m)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 (maplen * 4096)) :
    SepWP (tierCGroupInitPC26.rebase tierCGroupInitPl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
        (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
        (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
        (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
       (m ↦ₛ List.replicate 40 0#8) ∗
       (mb ↦ₛ List.replicate (maplen * 4096) 0#8) ∗ memMapped mb (maplen * 4096) ∗ F)
      (fun sf Q => ∃ actB : BitVec 8,
        let activeIdx := min (4080 / slotStride sc - 1) (cnt - 1)
        let after := tierCRootGroupSt st m mb sc (cnt - 1) maplen actB
        let cg := tierCRootGroup m mb sc (cnt - 1) maplen actB
        (actB &&& 31#8).toNat = activeIdx ∧
        sf.sp = sOrig.sp ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .lr = sOrig.readReg64 .lr ∧
        (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29],
          sf.readReg64 r = sOrig.readReg64 r) ∧
        MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost after ∧
        totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
        (∀ a, InRegion (cg.slotStart 0) cg.stride a → after.byteVal a = 0#8) ∧
        (Q ⊢ AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
          (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
          (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
          (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) ∗
         MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost after ∗ F))
      (fun _ => ⌜False⌝) := by
  obtain ⟨hlo, hhi, hlenlo, _, hlenhi, h25, hlast, hcap⟩ := hOk
  have hmaplo : 1 ≤ maplen := by omega
  have hmaphi : maplen ≤ 256 := by omega
  have hMapPos : 0 < maplen := by omega
  have hLast31 : cnt - 1 ≤ 31 := by omega
  have hcnt : cnt - 1 + 1 = cnt := by omega
  have hMbNeg1 : mb ≠ BitVec.allOnes 64 := by
    intro hz; rw [hz] at hMbHi; have : (BitVec.allOnes 64).toNat = 2^64 - 1 := by decide
    rw [this] at hMbHi; omega
  have ha : sc < st.ctx.active.length := by rw [hw.ctx_lens.1]; exact hsc
  have hu : sc < st.ctx.usageByClass.length := by rw [hw.ctx_lens.2.1]; exact hsc
  obtain ⟨CtxRest, hCtxSp, hCtxFold⟩ := ctx_split_fields tierCEnframeStoreAddrs.ctx st.ctx
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
  let Saved := AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
    (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
    (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
    (sOrig.readReg64 .x27) (sOrig.readReg64 .x28)
  let RestCore := ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st
  let InitF := Saved ∗
    (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ 0#64) ∗
    ((m + 24#64) ↦₃₂ 0#32) ∗ ((m + 28#64) ↦₃₂ 0#32) ∗
    ((tierCEnframeStoreAddrs.ctx + 80#64) ↦₆₄* st.ctx.active) ∗
    ((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗
    ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
    ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest ∗
    (mb ↦ₛ List.replicate (maplen * 4096) 0#8) ∗ memMapped mb (maplen * 4096) ∗ RestCore ∗ F
  apply SepWP.weaken_pre (P' := ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((m + 32#64) ↦₆₄ 0#64) ∗ InitF)
    (Entails.of_eq (by rw [coreSt_eq_parts hw, hCtxSp, split_rep40_zero]; dsimp only [InitF, RestCore, Saved]; ac_rfl))
  refine SepWP.seq (tierCAllocatorVm_group_root_init s m mb st.ctx.mmapCounter sc cnt maplen InitF
    hsc hlo hhi hmaplo hmaphi hMbNeg1 hpc hrun hx0 hx19 hx20 hx22 hx24 hx26) ?_
  rintro sm Qm hpcm hrunm ⟨_, hspm, halm, hpermm, hphysm, hpspm, h0m, h1m, h2m, h28m, hrm, rfl⟩
  obtain ⟨ActRest, hActSp, hActFold⟩ := words64_focus_set (tierCEnframeStoreAddrs.ctx + 80#64) st.ctx.active sc ha
  obtain ⟨UseRest, hUseSp, hUseFold⟩ := words64_focus_set (tierCEnframeStoreAddrs.ctx + 464#64) st.ctx.usageByClass sc hu
  let PubF := ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ (st.ctx.mmapCounter + 1#32)) ∗
    ActRest ∗ UseRest ∗
    ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
    ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest ∗
    ((mb + 9#64) ↦ₛ List.replicate (maplen * 4096 - 9) 0#8) ∗
    memMapped mb (maplen * 4096) ∗ RestCore ∗ F
  have hPre := tierCAllocatorVm_group_publish sOrig.sp (sOrig.readReg64 .lr) m mb
    (st.ctx.usageByClass[sc]'hu) 0#64 0#64 0#32 0#32 0#8
    (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
    (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
    (sOrig.readReg64 .x27) (sOrig.readReg64 .x28) (sOrig.readReg64 .x29)
    sc (min (4080 / slotStride sc - 1) (cnt - 1)) (cnt - 1) maplen none 0 true PubF (fun _ => ⌜False⌝)
    hsc hLast31 (Nat.min_le_right _ _) hpcm hrunm (hspm.trans hsp) (halm.trans hal)
    ((hrm .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22)
    ((hrm .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23)
    ((hrm .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21)
    ((hrm .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx19)
    h0m h1m h2m h28m
  apply SepWP.weaken_pre (P' :=
    ((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗
    ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ st.ctx.usageByClass[sc]'hu) ∗
    (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ 0#64) ∗
    ((m + 24#64) ↦₃₂ 0#32) ∗ ((m + 28#64) ↦₃₂ 0#32) ∗
    ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12)) ∗
    (mb ↦₆₄ 0#64) ∗ ((mb + 8#64) ↦₈ 0#8) ∗ Saved ∗ PubF) (Entails.of_eq (by
    dsimp only [InitF, PubF, Saved, AllocSlotSaved12]
    rw [hActSp, hAct0 ha, hUseSp, split_mmap_hdr9 mb (by omega)]
    ac_rfl))
  simp only [Saved, AllocSlotSaved12, sepConj_assoc]
  refine SepWP.mono hPre ?_
  rintro sf Qf _ _ ⟨_, hspf, _, hpspf, hpermf, hphysf, _, h0f, h19f, h20f, h21f, h22f, h23f,
    h24f, h25f, h26f, h27f, h28f, h29f, hlrf, actB, hActB, hQf⟩
  have hbrk : sf.brk = s.brk := hpspf.2.1.trans hpspm.2.1
  have hget : st.ctx.usageByClass.getD sc 0#64 = st.ctx.usageByClass[sc]'hu := by
    simp [List.getD, List.getElem?_eq_getElem hu]
  let after := tierCRootGroupSt st m mb sc (cnt - 1) maplen actB
  let cg := tierCRootGroup m mb sc (cnt - 1) maplen actB
  obtain ⟨hwf, hcost, hcount, _, _, _, _, _, hzero, hbundle⟩ :=
    tierCRootGroupSt_bundle (γ := γ) hw hsc hscPos hAct0 hRes hMapPos hMbLo hMbAl hMbHi h25 hlenhi
      (fun hl0 => hlast (by omega)) hLast31 (by rw [hActB]; exact Nat.min_le_right _ _)
      (by simpa only [hcnt, Nat.mul_div_cancel _ (by decide : 0 < 4096)] using hcap) hDisj
  refine ⟨actB, hActB, hspf, hpspm.trans hpspf, hpermf.trans hpermm, hphysf.trans hphysm,
    h0f, hlrf, ?_, hbrk.symm ▸ hwf, hcost, hcount, hzero, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hCtx : (((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ (st.ctx.mmapCounter + 1#32)) ∗
        (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗ ActRest) ∗
        (((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄
          (st.ctx.usageByClass[sc]'hu + BitVec.ofNat 64 cnt)) ∗ UseRest) ∗
        ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
        ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
        ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest) =
        (tierCEnframeStoreAddrs.ctx ↦ₛ after.ctx.toBytes) := by
      rw [hActFold, hUseFold]
      simpa only [after, tierCRootGroupSt, tierCRootGroup, GroupDesc.cnt, hcnt, hget] using
        hCtxFold (st.ctx.mmapCounter + 1#32) (st.ctx.active.set sc m)
          (st.ctx.usageByClass.set sc (st.ctx.usageByClass[sc]'hu + BitVec.ofNat 64 cnt))
          st.ctx.unmapSeq st.ctx.bounces st.ctx.seq
          (by simp [hw.ctx_lens.1]) (by simp [hw.ctx_lens.2.1]) hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    have hcg : cg = _ := show cg =
      { metaPtr := m, prev := m, next := m, mem := mb,
        availMask := ((2#32 <<< BitVec.ofNat 32 (min (4080 / slotStride sc - 1) (cnt - 1))) - 1#32) - 1#32,
        freedMask := (2#32 <<< BitVec.ofNat 32 (cnt - 1)) +
          ~~~((2#32 <<< BitVec.ofNat 32 (min (4080 / slotStride sc - 1) (cnt - 1))) - 1#32),
        lastIdx := cnt - 1, sc := sc, maplen := maplen, activeByte := actB,
        parentMeta := none, nestedCap := 0,
        slots := newGroupSlots (cnt - 1) (min (4080 / slotStride sc - 1) (cnt - 1)), freshZero := true } from by
      dsimp only [cg, tierCRootGroup]; rw [hActB]
    dsimp only at hQf
    rw [← hcg] at hQf
    refine Entails.trans (Entails.of_eq hQf) ?_
    have hBundleF := sepConj_mono_left hbundle (Q := Saved ∗ F)
    rw [hbrk]
    refine Entails.trans ?_ (Entails.trans hBundleF (by dsimp only [Saved, AllocSlotSaved12]; sep_entail))
    dsimp only [PubF, RestCore, Saved, AllocSlotSaved12] at *
    rw [← hCtx, ← fold_mmap_hdr9 mb m actB (maplen * 4096 - 9)]
    unfold MallocngCoreFixedA
    rw [hcnt]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
