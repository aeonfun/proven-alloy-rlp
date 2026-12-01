module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotDispatch
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Real full-freed check and active-group scan, with both rotation cases. -/

private theorem byteMap_focus_meta2 {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    {g g1 : GroupDesc} (hg : g ∈ st.groups) (hg1 : g1 ∈ st.groups)
    (hNeM : g1.metaPtr ≠ g.metaPtr) :
    ∃ Rest2 : SepProp,
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
        ((g.metaPtr ↦ₛ g.metaBytes) ∗ ((g1.metaPtr ↦ₛ g1.metaBytes) ∗ Rest2)) := by
  obtain ⟨_, _, _, hMReadG, hMOwnG⟩ := meta_ownedRw_of_mem_groups hwf hg
  obtain ⟨_, _, _, hMRead1, hMOwn1⟩ := meta_ownedRw_of_mem_groups hwf hg1
  have hDisj : DisjointRegions g1.metaPtr 40 g.metaPtr 40 :=
    (allMetaSlots_info hwf ((hwf.free_bump_metas_wf.2.2.2.2.2 g1.metaPtr).mp
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hg1)))))).2.2.2.2
      g.metaPtr ((hwf.free_bump_metas_wf.2.2.2.2.2 g.metaPtr).mp
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hg))))) hNeM.symm
  let P1 := fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a
  have hMOwn1P1 : ∀ a, InRegion g1.metaPtr 40 a → P1 a ∧ a ∈ st.masterDom := fun a ha =>
    ⟨⟨(hMOwn1 a ha).1, fun hInG => DisjointRegions.not_both hDisj ha hInG⟩, (hMOwn1 a ha).2⟩
  refine ⟨ByteMap st.masterDom (fun a => P1 a ∧ ¬ InRegion g1.metaPtr 40 a) st.byteVal, ?_⟩
  rw [(slot_byteMap_update40 hwf.masterDom_wf.1 st.byteVal
    (readBytesFromMap_length st.byteVal g.metaPtr 40) hMOwnG).1, hMReadG,
    (slot_byteMap_update40 hwf.masterDom_wf.1 st.byteVal
      (readBytesFromMap_length st.byteVal g1.metaPtr 40) hMOwn1P1).1, hMRead1]

theorem raw_slot_a8_to_c8 [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hFrNe : g.freedMask ≠ 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_a8) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_c8) s
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧
          g1.sc = sc ∧ g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          sf.readReg32 .x4 = g1.freedMask ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf312 := raw_slot_add_312_fetch rawPl26.base (fun _ => none)
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have hHead1 : st.ctx.active[sc]'h1 = g.metaPtr := hHead h1
  obtain ⟨hLast, _⟩ := group_lastIdx_maplen_bounds hwf hg
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active (rawAllocatorAddrs rawMpl).ctx st.ctx hwf.ctx_lens.1 hsc g.next
  have hActAddr := active_slot_addr_eq (rawAllocatorAddrs rawMpl).ctx hsc
  obtain ⟨hB0Mask, hMaskEq⟩ := lsl2_sub1_of_byte (g.packedWord.extractLsb' 0 8)
  have hB0Eq : ((g.packedWord.extractLsb' 0 8) &&& 0x1f#8).toNat = g.lastIdx := by
    have hByte0Last := (GroupDesc.packedWord_byte0 g hLast).2
    have hZ : BitVec.setWidth 32 (BitVec.zeroExtend 64 (g.packedWord.extractLsb' 0 8)) =
        (g.packedWord.extractLsb' 0 8).zeroExtend 32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      have hbLt := (g.packedWord.extractLsb' 0 8).isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hZ, hByte0Last] at hB0Mask
    have ht := congrArg BitVec.toNat hB0Mask
    simp only [BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32),
        Nat.mod_eq_of_lt (by have := ((g.packedWord.extractLsb' 0 8) &&& 0x1f#8).isLt; omega)] at ht
    exact ht.symm
  rw [hB0Eq] at hMaskEq
  conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
  dsimp only [allocSlotOff_a8, allocSlotOff_c8] at hpc ⊢
  wp_steps
  wp_if hFull
  · wp_steps
    wp_if hTbz
    · refine SepWP.done (by simp) (by simp [hrun])
        ⟨st, g, hg, by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
         AllocSlotStPres.rfl, hScEq, hAv0, hFrNe, hHead,
         by simpa using hx2, by simp [State.readReg32, hFull],
         fun r r0 r1 _ r3 r4 => by
           simp only [State.readReg64_setPC, State.readReg64_setPState,
             State.readReg64_writeReg64_ne, ne_eq, r0, r1, r3, r4, not_false_eq_true], ?_⟩
      simp only [State.setPC, State.setPState, State.writeReg64]
      conv => rhs; rw [coreSt_eq_parts hwf, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
    · by_cases hNxSelf : g.next = g.metaPtr
      · conv => arg 4; rw [hNxSelf]
        iterate 3 wp_step
        wp_str64_cl m hm hcl hcl1
        wp_steps
        have hSetSelf : { st.ctx with active := st.ctx.active.set sc g.next } = st.ctx := by
          cases hctx : st.ctx; simp [hNxSelf, ← hHead1, hctx]
        refine SepWP.done (by simp) (by simp [hrun])
          ⟨st, g, hg, by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]),
           AllocSlotStPres.rfl, hScEq, hAv0, hFrNe, hHead,
           by simp, by simp [State.readReg32, hFull],
           fun r r0 r1 r2 r3 r4 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r3, r4, not_false_eq_true], ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64]
        have hAbsSelf : (((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ g.metaPtr ∗ RestAct) =
            ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) := by rw [← hNxSelf, hCtxAbs, hSetSelf]
        conv => rhs; rw [coreSt_eq_parts hwf, ← hAbsSelf, hBmMeta, GroupDesc.metaBytes_pointsTo, hNxSelf]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
      · obtain ⟨hwfRot, g1, hg1Mem, hg1Meta, hg1Sc, hg1Av0, hg1FrNe, _⟩ :=
          tryAvail_rotate_wf hwf hsc hg hScEq hHead1 hAv0 hFrNe
        obtain ⟨Rest2, hBmMeta2⟩ := byteMap_focus_meta2 hwf hg hg1Mem (hg1Meta ▸ hNxSelf)
        have hSwapMeta : ∀ Z : SepProp,
            (g.metaPtr ↦₆₄ g.prev ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next ∗
              ((g.metaPtr + 16#64) ↦₆₄ g.mem ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask ∗
              ((g.metaPtr + 28#64) ↦₃₂ g.freedMask ∗
              ((g.metaPtr + 32#64) ↦₈ (g.packedWord.extractLsb' 0 8) ∗
              ((g.metaPtr + 33#64) ↦ₛ (unpack64 g.packedWord).tail ∗ (RestMeta ∗ Z)))))))) =
            (g.metaPtr ↦₆₄ g.prev ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next ∗
              ((g.metaPtr + 16#64) ↦₆₄ g.mem ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask ∗
              ((g.metaPtr + 28#64) ↦₃₂ g.freedMask ∗ ((g.metaPtr + 32#64) ↦₆₄ g.packedWord ∗
              (g1.metaPtr ↦₆₄ g1.prev ∗ ((g1.metaPtr + 8#64) ↦₆₄ g1.next ∗
              ((g1.metaPtr + 16#64) ↦₆₄ g1.mem ∗ ((g1.metaPtr + 24#64) ↦₃₂ g1.availMask ∗
              ((g1.metaPtr + 28#64) ↦₃₂ g1.freedMask ∗ ((g1.metaPtr + 32#64) ↦₆₄ g1.packedWord ∗
              (Rest2 ∗ Z))))))))))))) := fun Z => by
          rw [← split_m32_byte0 g.metaPtr g.packedWord]
          have h1 :
              (g.metaPtr ↦₆₄ g.prev ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next ∗
                ((g.metaPtr + 16#64) ↦₆₄ g.mem ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask ∗
                ((g.metaPtr + 28#64) ↦₃₂ g.freedMask ∗ ((g.metaPtr + 32#64) ↦₆₄ g.packedWord ∗ (RestMeta ∗ Z))))))) =
              ((g.metaPtr ↦ₛ g.metaBytes) ∗ (RestMeta ∗ Z)) := by
            rw [GroupDesc.metaBytes_pointsTo g.metaPtr g]; simp only [sepConj_assoc]
          rw [h1, ← sepConj_assoc, ← hBmMeta, hBmMeta2,
            GroupDesc.metaBytes_pointsTo g.metaPtr g, GroupDesc.metaBytes_pointsTo g1.metaPtr g1]
          simp only [sepConj_assoc]
        conv => arg 4; rw [hSwapMeta, hg1Meta]
        iterate 3 wp_step
        wp_str64_cl m hm hcl hcl1
        wp_steps
        let h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
        let st1 : MallocngSt :=
          { st with
            ctx := { st.ctx with active := st.ctx.active.set sc g.next }
            activeLists := st.activeLists.set sc ((st.activeLists[sc]'h2).tail ++ [g.metaPtr]) }
        refine SepWP.done (by simp) (by simp [hrun])
          ⟨st1, g1, hg1Mem, by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]),
           ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1],
            fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1, Cost.GroupsGrpMono.refl _⟩,
           hg1Sc, hg1Av0, hg1FrNe,
           fun h1' => by simp [st1, hg1Meta],
           by simp [hg1Meta], by simp [State.readReg32],
           fun r r0 r1 r2 r3 r4 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r3, r4, not_false_eq_true], ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwfRot ⊢
        have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
        have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
            ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
        have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
            ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
        have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
            MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
        conv => rhs; rw [coreSt_eq_parts hwfRot, ← hCtxAbs, ← hBmEq, hBmMeta2, GroupDesc.metaBytes_pointsTo g.metaPtr g, GroupDesc.metaBytes_pointsTo g1.metaPtr g1, hg1Meta, ← hProtEq, ← hMapEq, ← hFix]; simp only [sepConj_assoc]
  · refine SepWP.done (by simp) (by simp [hrun])
      ⟨st, g, hg, by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
       AllocSlotStPres.rfl, hScEq, hAv0, hFrNe, hHead,
       by simpa using hx2, by simp [State.readReg32],
       fun r r0 r1 _ r3 r4 => by
         simp only [State.readReg64_setPC, State.readReg64_setPState,
           State.readReg64_writeReg64_ne, ne_eq, r0, r1, r3, r4, not_false_eq_true], ?_⟩
    simp only [State.setPC, State.setPState, State.writeReg64]
    conv => rhs; rw [coreSt_eq_parts hwf, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]


end CaseStudies.AlloyRlp.Proofs.Raw
