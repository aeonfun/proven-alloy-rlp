/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotBounces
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

abbrev tierCSlotBumpMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotBump 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [336 → 380, 404 → 448]
gen_placed_odd_sites tierCSlotBumpPC26 tierCSlotBumpLib26 tierCSlotBumpTree26
  tierCSlotBump26_code_eq tierCSlotBump26_tree_size
  via_placement tierCSlotBumpPl26 tierCSlotBumpPlaceable26 [340 → 340]

@[simp, arm64_norm, wp_norm] theorem tierCSlotBump_sizeClasses [RlpTierCHeapPlaced] :
    tierCSlotBumpPl26.ρ "__malloc_size_classes" = tierCEnframeStoreAddrs.sizeClasses := by
  have hl : lookupBlockSym "__malloc_size_classes" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotBumpPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

private theorem tierCSlotBump_stride_props {sc : Nat} (hsc : sc < 48) :
    BitVec.ofNat 64 (2 * sc) = (BitVec.ofNat 64 sc) <<< 1 ∧
    (BitVec.setWidth 32 (BitVec.ofNat 16 (sizeClass sc)) <<< 4) =
      BitVec.ofNat 32 (slotStride sc) := by
  have hAll : (List.range 48).all (fun k => decide (
      BitVec.ofNat 64 (2 * k) = (BitVec.ofNat 64 k) <<< 1 ∧
      (BitVec.setWidth 32 (BitVec.ofNat 16 (sizeClass k)) <<< 4) =
        BitVec.ofNat 32 (slotStride k))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hAll sc (List.mem_range.mpr hsc))

private theorem and_imm32_0x1f_byte (b0 : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 b0 &&& 0x1f0000001f#64) =
      b0.zeroExtend 32 &&& 0x1f#32 := by
  bv_robdd

private theorem bfxil_w32_0_5_byte (oldB : BitVec 8) (v : BitVec 32) :
    BitVec.setWidth 8
      (BitVec.setWidth 64 oldB &&& 0xffffffffffffffe0#64 |||
        (BitVec.setWidth 64 v >>> 0 &&& 31#64)) =
    (oldB &&& 0xe0#8) ||| (v.truncate 8 &&& 0x1f#8) := by
  bv_robdd

/-- Actual active-index bump, including terminating page scan, clamp and byte
store, with complete successor ownership and exact physical/permission state. -/
theorem tierCAllocatorVm_slot_bump [RlpTierCHeapPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hLt : g.activeIdx < g.lastIdx)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = tierCSlotBumpPl26.base + 336#64) (hrun : s.status = .Running)
    (hx4 : s.readReg64 .x4 = g.metaPtr) (hx5 : s.readReg64 .x5 = g.mem)
    (hw3 : s.readReg32 .x3 = BitVec.ofNat 32 g.activeIdx) :
    SepWP (tierCSlotBumpPC26.rebase tierCSlotBumpPl26.base (fun _ => none))
      (tierCSlotBumpPl26.base + 264#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
          AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
          g1.metaPtr = g.metaPtr ∧ g1.sc = sc ∧ g1.availMask = 0#32 ∧
          ((2#32 <<< g1.activeIdx) - 1#32) &&& g1.freedMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x6 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗
            MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame))
      (fun _ => ⌜False⌝) := by
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
  obtain ⟨hLast, hMapLt⟩ := group_lastIdx_maplen_bounds hwf hg
  have hScPos : 1 ≤ sc := ((hwf.active_wf sc h1 h2).2.2.2.2.2.2 g hg hScEq hLt).2
  obtain ⟨cntF, spanF, hPs, hCntLo, hCntHi⟩ :=
    pageSpanSteps_terminates hScPos hsc (by omega : g.activeIdx < 31)
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  refine SepWP.seq (mid := tierCSlotBumpPl26.base + 356#64)
    (Mid := fun s1 P1 =>
      s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ PureStatePres s s1 ∧ s1.mem = s.mem ∧ s1.physMemAvail = s.physMemAvail ∧
      s1.readReg64 .x0 = tierCEnframeStoreAddrs.sizeClasses ∧
      s1.readReg64 .x1 = BitVec.ofNat 64 sc ∧
      s1.readReg32 .x3 = BitVec.ofNat 32 (g.activeIdx + 2) ∧
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → s1.readReg64 r = s.readReg64 r) ∧
      P1 = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)) ?_ ?_
  · have hw0_3 : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 3#5)) = BitVec.ofNat 32 g.activeIdx := hw3
    have hPkdSc := (GroupDesc.packedWord_fields g hLast (by omega) hMapLt).2.2.2
    conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]; simp only [sepConj_assoc]

    wp_steps 5
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
       by simp,
       by simp,
       by simp [State.readReg32, BitVec.truncate_eq_setWidth, hw0_3, BitVec.ofNat_add],
       fun r r0 r1 r3 => ?_,
       by rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]⟩
    simp only [State.readReg64_setPC,
      State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r3,
      State.readReg64_writeReg64_ne _ _ _ _ r0]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hphys1, hs1_0, hs1_1, hs1_3, hr1, rfl⟩
    obtain ⟨RestSc, hRoSc⟩ := split_roTables_sizeClass tierCEnframeStoreAddrs hsc Frame
    obtain ⟨hScOff, hStrideShift⟩ := tierCSlotBump_stride_props hsc
    refine SepWP.seq (mid := tierCSlotBumpPl26.base + 384#64)
      (Mid := fun s2 P2 =>
        s2.sp = s.sp ∧ s2.spAligned = s.spAligned ∧ PureStatePres s s2 ∧ s2.mem = s.mem ∧ s2.physMemAvail = s.physMemAvail ∧
        s2.readReg32 .x6 = BitVec.ofNat 32 (slotStride sc) ∧
        s2.readReg32 .x3 = BitVec.ofNat 32 (g.activeIdx + 2) ∧
        s2.readReg32 .x1 = BitVec.ofNat 32 (g.activeIdx + 2) * BitVec.ofNat 32 (slotStride sc) + 16#32 ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → s2.readReg64 r = s.readReg64 r) ∧
        P2 = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)) ?_ ?_
    · have hw1_3 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 3#5)) = BitVec.ofNat 32 (g.activeIdx + 2) := hs1_3
      conv => arg 4; rw [hRoSc, hScOff]; simp only [sepConj_assoc]

      wp_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simpa using hsp1, by simpa [State.spAligned] using hal1, hpsp1.trans psp_rfl, hmem1, hphys1,
         by simpa [State.readReg32, BitVec.truncate_eq_setWidth] using hStrideShift,
         by simpa [State.readReg32] using hs1_3,
         by simp [State.readReg32, BitVec.truncate_eq_setWidth, hw1_3, hStrideShift],
         fun r r0 r1 r3 r6 => ?_,
         by rw [hRoSc, hScOff]⟩
      refine Eq.trans ?_ (hr1 r r0 r1 r3)
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r0,
        State.readReg64_writeReg64_ne _ _ _ _ r6]
    · rintro s2 P2 hpc2 hrun2 ⟨hsp2, hal2, hpsp2, hmem2, hphys2, hs2_6, hs2_3, hs2_1, hr2, rfl⟩
      refine SepWP.seq
        (tierCAllocatorVm_slot_page_span hPs s2 _ hpc2 hrun2 hs2_6 hs2_3 hs2_1) ?_
      rintro s3 P3 hpc3 hrun3 ⟨_, hsp3, hal3, hpsp3, hmem3, hphys3, hs3_3, hr3, rfl⟩
      have hs3_4 : s3.readReg64 .x4 = g.metaPtr :=
        (hr3 .x4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hr2 .x4 (by decide) (by decide) (by decide) (by decide)).trans hx4)
      have hs3_5 : s3.readReg64 .x5 = g.mem :=
        (hr3 .x5 (by decide) (by decide) (by decide) (by decide)).trans
          ((hr2 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
      refine SepWP.seq (mid := tierCSlotBumpPl26.base + 412#64)
        (Mid := fun s4 P4 =>
          s4.sp = s.sp ∧ s4.spAligned = s.spAligned ∧ PureStatePres s s4 ∧ s4.mem = s.mem ∧ s4.physMemAvail = s.physMemAvail ∧
          s4.readReg64 .x0 = BitVec.zeroExtend 64 (g.packedWord.extractLsb' 0 8) ∧
          s4.readReg64 .x2 = g.metaPtr ∧
          s4.readReg32 .x3 = cntF ∧
          s4.readReg64 .x5 = g.mem ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x6 → s4.readReg64 r = s.readReg64 r) ∧
          P4 = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
            MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)) ?_ ?_
      · change s3.pc = tierCSlotBumpPl26.base + 404#64 at hpc3
        conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
        wp_steps 2
        refine SepWP.done rfl (by simp [hrun3])
          ⟨by simpa using hsp3.trans hsp2, by simpa [State.spAligned] using hal3.trans hal2,
           (hpsp2.trans hpsp3).trans psp_rfl, hmem3.trans hmem2, hphys3.trans hphys2,
           by simp, by simp,
           by simpa [State.readReg32] using hs3_3, by simpa using hs3_5,
           fun r r0 r1 r2 r3 r6 => ?_,
           by rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]⟩
        refine Eq.trans ?_ ((hr3 r r0 r1 r2 r3).trans (hr2 r r0 r1 r3 r6))
        simp only [State.readReg64_setPC,
          State.readReg64_writeReg64_ne _ _ _ _ r2, State.readReg64_writeReg64_ne _ _ _ _ r0]
      · rintro s4 P4 hpc4 hrun4 ⟨hsp4, hal4, hpsp4, hmem4, hphys4, hs4_0, hs4_2, hs4_3, hs4_5, hr4, rfl⟩
        let wMax := BitVec.ofNat 32 (g.lastIdx + 1)
        let wSel := if wMax.sle cntF then wMax else cntF
        let wNew := wSel - 1#32
        let newActB : BitVec 8 := (g.activeByte &&& 0xe0#8) ||| (wNew.truncate 8 &&& 0x1f#8)
        obtain ⟨hClampLo, hClampHi⟩ := bump_clamp_props g.activeByte hLast hLt hCntLo hCntHi
        obtain ⟨hg1Mem, hActFrNe1, hwf1, hCnt1, hEff1, hDyn1, hProt1, hMap1, hBmExt1, hBmAbs1⟩ :=
          tryAvail_bump_activeIdx_absorb hwf hsc hg hScEq (hHead h1) hLt
            (newActByte := newActB) hClampLo hClampHi
        have hw4_3 : BitVec.setWidth 32 (s4.readReg64 (Reg.gpr 3#5)) = cntF := hs4_3
        have hByte0Last : (g.packedWord.extractLsb' 0 8).zeroExtend 32 &&& 0x1f#32 =
            BitVec.ofNat 32 g.lastIdx := (GroupDesc.packedWord_byte0 g hLast).2
        conv => arg 4; rw [coreSt_eq_parts hwf, hBmExt1, pointsToBytes_singleton]; simp only [sepConj_assoc]

        wp_steps 7
        wp_str8_perm m1 hm1
        wp_steps
        have hMaxAdd : BitVec.ofNat 32 g.lastIdx + 1#32 = BitVec.ofNat 32 (g.lastIdx + 1) := by
          simp [BitVec.ofNat_add]
        let g1 : GroupDesc := { g with activeByte := newActB }
        let fG : GroupDesc → GroupDesc := fun u => if u.metaPtr == g.metaPtr then g1 else u
        let st1 : MallocngSt :=
          { st with groups := st.groups.map fG, byteVal := writeBytesToMap st.byteVal (g.mem + 8#64) [newActB] }
        have hFlow : TierCSlotClaimsPres st st1 :=
          TierCSlotClaimsPres.replace hwf.groups_nodup.1 hg rfl rfl rfl
        have hBrkEq : s4.brk = s.brk := hpsp4.2.1
        have hwf1' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s4.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwf1
        refine SepWP.done rfl (by simp [hrun4])
          ⟨st1, g1, hg1Mem, by simp [hrun4], by simpa using hsp4,
           by simpa [State.spAligned] using hal4, hpsp4.trans psp_rfl, hm1.trans (congrArg Memory.perm hmem4), hphys4,
           ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, rfl, fun _ _ _ _ => rfl,
            groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _)⟩, hFlow,
           rfl, hScEq, hAv0, hActFrNe1, fun h1' => hHead h1',
           by simpa using hs4_2,
           fun r r0 r1 r2 r3 r6 => ?_, ?_⟩
        · refine Eq.trans ?_ (hr4 r r0 r1 r2 r3 r6)
          simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r0]
        · simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1' ⊢
          have hFix : MallocngCoreFixedA γ tierCEnframeStoreAddrs st = MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 := rfl
          have hCtxPts : (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) = (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) := rfl
          simp only [BitVec.truncate_eq_setWidth]
          rw [and_imm32_0x1f_byte, hByte0Last, hMaxAdd, bfxil_w32_0_5_byte]
          rw [← pointsToBytes_singleton (g.mem + 8#64) newActB]
          rw [coreSt_eq_parts hwf1', ← hBmAbs1, hCtxPts, hProt1, hMap1, hFix]
          dsimp only [st1, g1, fG, newActB, wNew, wSel, wMax]
          simp only [sepConj_assoc]

end CaseStudies.AlloyRlp.Proofs
