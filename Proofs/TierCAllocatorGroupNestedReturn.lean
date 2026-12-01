module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedComplete
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Real successful parent return loads, now framed over the full current
concrete heap and all read-only tables. No caller ownership is lost. -/
theorem tierCAllocatorVm_group_nested_load_core [RlpTierCHeapPlaced]
    (s : State) (inflight pSc pIdx : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (st : MallocngSt) (pg : GroupDesc) (F : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hpg : pg ∈ st.groups) (hpgSc : pg.sc = pSc) (h24 : pSc ≤ 24) (hIdx31 : pIdx ≤ 31)
    (hActive : ∀ ha : pSc < st.ctx.active.length, st.ctx.active[pSc]'ha = pg.metaPtr)
    (hpc : s.pc = tierCGroupNestedLoadPl26.base + 1772#64) (hrun : s.status = .Running)
    (hw0 : s.readReg32 .x0 = BitVec.ofNat 32 pIdx) (hw25 : s.readReg32 .x25 = BitVec.ofNat 32 pSc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx26 : s.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses) :
    let Pre := MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ F
    SepWP (tierCGroupNestedLoadPC26.rebase tierCGroupNestedLoadPl26.base (fun _ => none))
      (tierCGroupNestedLoadPl26.base + 1936#64) s Pre
      (fun sf Q => sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        sf.readReg64 .x2 = BitVec.zeroExtend 64 st.ctx.mmapCounter ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4) ∧
        sf.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        sf.readReg64 .x6 = BitVec.ofNat 64 pg.stride ∧ sf.readReg64 .x7 = pg.metaPtr ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x7 → r ≠ .x25 → r ≠ .x26 → sf.readReg64 r = s.readReg64 r) ∧ Q = Pre)
      (fun _ => ⌜False⌝) := by
  intro Pre
  have hsc48 : pSc < 48 := by omega
  have ha : pSc < st.ctx.active.length := by rw [hw.ctx_lens.1]; exact hsc48
  obtain ⟨CtxRest, hCtxSp, hCtxFold⟩ := ctx_split_fields tierCEnframeStoreAddrs.ctx st.ctx
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
  obtain ⟨ActRest, hActSp, hActFold⟩ := words64_focus_set (tierCEnframeStoreAddrs.ctx + 80#64) st.ctx.active pSc ha
  obtain ⟨_, _, _, hMetaBs, hMetaOwn⟩ := meta_ownedRw_of_mem_groups hw hpg
  have hBmSplit := ByteMap_extract_slice hw.masterDom_wf.1 (keep := OwnedRwByte st) st.byteVal pg.metaPtr
    (n := 40) (by decide) (fun a ha => (hMetaOwn a ha).2) (fun a ha => (hMetaOwn a ha).1)
  rw [hMetaBs] at hBmSplit
  have hpgWf := hw.groups_wf pg hpg
  have hLast31 := hpgWf.2.1
  have hMapHi : 0 < pg.maplen → pg.maplen * 4096 ≤ 2 ^ 48 := by
    intro hp
    have := hpgWf.2.2.2.2.2.2.1
    simp [GroupDesc.totalBytes, hp] at this
    omega
  have hMap52 : pg.maplen < 2 ^ 52 := by by_cases hp : 0 < pg.maplen; have := hMapHi hp; omega; omega
  have hNested : pg.maplen = 0 → 1 ≤ pg.lastIdx := by
    intro hz
    exact (hpgWf.2.2.2.2.2.2.2.2.2.2.2.2.1 hz).1
  let RoRest := (tierCEnframeStoreAddrs.medCntTab ↦ᵣ medCntTabBytes) ∗
    (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗
    (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ debruijn32Table) ∗
    (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table)
  have hRoSplit : MallocngRoTablesA tierCEnframeStoreAddrs =
      (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ RoRest := by
    unfold MallocngRoTablesA MallocngRoTablesAt
    dsimp only [RoRest]
    ac_rfl
  let Rest := ActRest ∗
    ((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗
    ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
    ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest ∗
    ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion pg.metaPtr 40 a) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ RoRest ∗ F
  have hSplit : Pre =
      ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
      ((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * pSc)) ↦₆₄ pg.metaPtr) ∗
      (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Rest := by
    dsimp only [Pre, Rest]
    rw [coreSt_eq_parts hw, hCtxSp, hActSp, hActive ha, hBmSplit, hRoSplit]
    ac_rfl
  rw [hSplit]
  refine SepWP.mono (tierCAllocatorVm_group_nested_load s st.ctx.mmapCounter pSc pIdx pg Rest
    h24 hIdx31 hpgSc hLast31 hMap52 hNested hMapHi hpc hrun hw0 hw25 hx22 hx26) ?_
  rintro sf Q _ _ ⟨hs, hsp, hal, hp, hm, hf, h1, h2, h3, h5, h6, h7, hr, hQ⟩
  exact ⟨hs, hsp, hal, hp, hm, hf, h1, h2, h3, h5, h6, h7, hr, hQ⟩

/-- Complete actual successful parent-return suffix, including every load,
header/footer store, zero loop, publication, ownership absorption and full RET. -/
theorem tierCAllocatorVm_group_nested_return [RlpTierCHeapPlaced]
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
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 cnt) :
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
  obtain ⟨_, _, _, h24, _, _⟩ := nestedParentSc_spec hsc hv
  rw [← hParent] at h24
  have hIdx31 : pIdx ≤ 31 := by
    have hwpg := hw.groups_wf pg hpg
    have hlen := hwpg.2.2.1
    have hlast := hwpg.2.1
    unfold GroupDesc.cnt at hlen
    omega
  let Saved := AllocSlotSaved12 sOrig.sp (sOrig.readReg64 .x29) (sOrig.readReg64 .lr)
    (sOrig.readReg64 .x19) (sOrig.readReg64 .x20) (sOrig.readReg64 .x21) (sOrig.readReg64 .x22)
    (sOrig.readReg64 .x23) (sOrig.readReg64 .x24) (sOrig.readReg64 .x25) (sOrig.readReg64 .x26)
    (sOrig.readReg64 .x27) (sOrig.readReg64 .x28)
  let LoadF := Saved ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F
  refine SepWP.weaken_pre (P' :=
    MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ LoadF)
    (Entails.of_eq (by dsimp only [LoadF, Saved]; ac_rfl)) ?_
  refine SepWP.seq (tierCAllocatorVm_group_nested_load_core s (inflight + 1) pSc pIdx γ brkStart b st pg LoadF
    hw hpg hpgSc h24 hIdx31 hActive hpc hrun hw0 hw25 hx22 hx26) ?_
  rintro sm Qm hpcm hrunm ⟨_, hspm, halm, hpspm, hmemm, hphysm,
    h1m, _, h3m, h5m, h6m, h7m, hrm, hQm⟩
  subst Qm
  have hreg : ∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x28], sm.readReg64 r = s.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hrm _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwM : MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sm.brk b.liveCost b.peakCost st :=
    hpspm.2.1.symm ▸ hw
  have hComplete := tierCAllocatorVm_group_nested_complete sOrig sm inflight sc cnt req pSc pIdx γ brkStart m b ivs st pg
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗ F) hwM hi hsc hReq hv hParent hpg hpIdx hClaim hpgSc hAct0 hRes
    hpcm hrunm (hspm.trans hsp) (halm.trans hal) h1m h3m h5m h6m h7m
    ((hreg .x19 (by simp)).trans hx19) ((hreg .x20 (by simp)).trans hx20)
    ((hreg .x21 (by simp)).trans hx21) ((hreg .x22 (by simp)).trans hx22)
    ((hreg .x23 (by simp)).trans hx23) ((hreg .x24 (by simp)).trans hx24)
    ((hreg .x28 (by simp)).trans hx28)
  conv at hComplete => arg 4; rw [hpspm.2.1]
  refine SepWP.weaken_pre (Entails.of_eq (by dsimp only [LoadF, Saved]; ac_rfl)) (SepWP.mono hComplete ?_)
  rintro sf Q _ _ ⟨off, bs, actB, hActB, hoff, hbytes, hspf, hpspf, hpermf, hphysf, htail⟩
  exact ⟨off, bs, actB, hActB, hoff, hbytes, hspf, hpspm.trans hpspf,
    hpermf.trans (congrArg Memory.perm hmemm), hphysf.trans hphysm, htail⟩

end CaseStudies.AlloyRlp.Proofs
