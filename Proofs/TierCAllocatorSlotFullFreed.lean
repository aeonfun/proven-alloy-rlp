/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotDequeue
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

local macro "psp_simp" : term => `(by simp [PureStatePres, MallocngProcPreserved])

abbrev tierCSlotFullMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotFull 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [168 → 196, 308 → 332]

@[simp, arm64_norm, wp_norm] theorem tierCSlotFull_context [RlpTierCHeapPlaced] :
    tierCSlotFullPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotFullPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCSlotFullPC26_rebase_fetch_0x138 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotFullPC26.rebase b X).fetch (b + 312#64) =
      some (.addSubImm .W64 .ADD .x0 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c0#32) (r :=
    { off := 312, kind := .addLo12, sym := "__malloc_context" }) tierCSlotFullPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotFull26_code_eq tierCSlotFull26_tree_size tierCSlotFullPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotFull_context] using
      (blk_target_ext_zero (lib := tierCSlotFullLib26) (pl := tierCSlotFullPl26)
        (r := { off := 312, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl


private theorem tierCSlotFull_focus_meta2 {inflight : Nat} {base brkStart brk : BitVec 64}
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

/-- Actual full-freed mask test, freeable-bit dispatch and optional active-head
rotation, retaining the complete concrete heap and exact physical reserve. -/
theorem tierCAllocatorVm_slot_full_freed [RlpTierCHeapPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc} (s : State)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hFrNe : g.freedMask ≠ 0#32)
    (Frame : SepProp)
    (hpc : s.pc = tierCSlotFullPl26.base + 168#64) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotFullPC26.rebase tierCSlotFullPl26.base (fun _ => none))
      (tierCSlotFullPl26.base + 200#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
          AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
          g1.sc = sc ∧ g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          sf.readReg32 .x4 = g1.freedMask ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
          (P_f ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      := by
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have hHead1 : st.ctx.active[sc]'h1 = g.metaPtr := hHead h1
  obtain ⟨hLast, _⟩ := group_lastIdx_maplen_bounds hwf hg
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active tierCEnframeStoreAddrs.ctx st.ctx hwf.ctx_lens.1 hsc g.next
  have hActAddr := active_slot_addr_eq tierCEnframeStoreAddrs.ctx hsc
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
  wp_steps 8
  wp_if hFull
  · wp_step
    wp_if hTbz
    · refine SepWP.done (by simp) (by simp [hrun])
        ⟨st, g, hg, by simp [hrun], by simp, by simp [State.spAligned], psp_simp, rfl, rfl,
         AllocSlotStPres.rfl, rfl, hScEq, hAv0, hFrNe, hHead,
         by simpa using hx2, by simp [State.readReg32, hFull],
         fun r r0 r1 _ r3 r4 => by
           simp only [State.readReg64_setPC, State.readReg64_setPState,
             State.readReg64_writeReg64_ne, ne_eq, r0, r1, r3, r4, not_false_eq_true], ?_⟩
      simp only [State.setPC, State.setPState, State.writeReg64]
      conv => rhs; rw [coreSt_eq_parts hwf, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
      exact Entails.refl _
    · by_cases hNxSelf : g.next = g.metaPtr
      · conv => arg 4; rw [hNxSelf]
        wp_steps 3
        wp_str64_perm m1 hm1
        wp_steps
        have hSetSelf : { st.ctx with active := st.ctx.active.set sc g.next } = st.ctx := by
          cases hctx : st.ctx; simp [hNxSelf, ← hHead1, hctx]
        refine SepWP.done (by simp) (by simp [hrun])
          ⟨st, g, hg, by simp [hrun], by simp, by simp [State.spAligned], psp_simp, hm1, rfl,
           AllocSlotStPres.rfl, rfl, hScEq, hAv0, hFrNe, hHead,
           by simp, by simp [State.readReg32, hFull],
           fun r r0 r1 r2 r3 r4 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r3, r4, not_false_eq_true], ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64]
        have hAbsSelf : ((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ g.metaPtr ∗ RestAct) =
            (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) := by rw [← hNxSelf, hCtxAbs, hSetSelf]
        conv => rhs; rw [coreSt_eq_parts hwf, ← hAbsSelf, hBmMeta, GroupDesc.metaBytes_pointsTo, hNxSelf]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
        exact Entails.refl _
      · obtain ⟨hwfRot, g1, hg1Mem, hg1Meta, hg1Sc, hg1Av0, hg1FrNe, _⟩ :=
          tryAvail_rotate_wf hwf hsc hg hScEq hHead1 hAv0 hFrNe
        obtain ⟨Rest2, hBmMeta2⟩ := tierCSlotFull_focus_meta2 hwf hg hg1Mem (hg1Meta ▸ hNxSelf)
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
        wp_steps 3
        wp_str64_perm m1 hm1
        wp_steps
        let h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
        let st1 : MallocngSt :=
          { st with
            ctx := { st.ctx with active := st.ctx.active.set sc g.next }
            activeLists := st.activeLists.set sc ((st.activeLists[sc]'h2).tail ++ [g.metaPtr]) }
        refine SepWP.done (by simp) (by simp [hrun])
          ⟨st1, g1, hg1Mem, by simp [hrun], by simp, by simp [State.spAligned], psp_simp, hm1, rfl,
           ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1],
            fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1, Cost.GroupsGrpMono.refl _⟩, rfl,
           hg1Sc, hg1Av0, hg1FrNe,
           fun h1' => by simp [st1, hg1Meta],
           by simp [hg1Meta], by simp [State.readReg32],
           fun r r0 r1 r2 r3 r4 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r3, r4, not_false_eq_true], ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwfRot ⊢
        have hFix : MallocngCoreFixedA γ tierCEnframeStoreAddrs st = MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 := rfl
        have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
            ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
        have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
            ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
        have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
            MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
        conv => rhs; rw [coreSt_eq_parts hwfRot, ← hCtxAbs, ← hBmEq, hBmMeta2, GroupDesc.metaBytes_pointsTo g.metaPtr g, GroupDesc.metaBytes_pointsTo g1.metaPtr g1, hg1Meta, ← hProtEq, ← hMapEq, ← hFix]; simp only [sepConj_assoc]
        exact Entails.refl _
  · refine SepWP.done (by simp) (by simp [hrun])
      ⟨st, g, hg, by simp [hrun], by simp, by simp [State.spAligned], psp_simp, rfl, rfl,
       AllocSlotStPres.rfl, rfl, hScEq, hAv0, hFrNe, hHead,
       by simpa using hx2, by simp [State.readReg32],
       fun r r0 r1 _ r3 r4 => by
         simp only [State.readReg64_setPC, State.readReg64_setPState,
           State.readReg64_writeReg64_ne, ne_eq, r0, r1, r3, r4, not_false_eq_true], ?_⟩
    simp only [State.setPC, State.setPState, State.writeReg64]
    conv => rhs; rw [coreSt_eq_parts hwf, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
    exact Entails.refl _


end CaseStudies.AlloyRlp.Proofs
