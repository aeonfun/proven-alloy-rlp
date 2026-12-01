module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedOffsetStores
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6b

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Real parent index/offset stores and both reserve-footer branches.
All five stores retain exact permissions, physical budget and untouched
parent-slot bytes; nonzero reserve is derived from the actual branch. -/
theorem raw_slot_nested_reserve_stores [RlpRawPlaced]
    (s : State) (pSc pIdx off : Nat) (pg : GroupDesc) (bs1 : List (BitVec 8)) (Frame : SepProp)
    (hpIdx31 : pIdx ≤ 31) (hpStrLo : 16 ≤ slotStride pSc) (hpStrDiv : slotStride pSc % 16 = 0)
    (hStrHi : pg.stride ≤ 65524) (hStrDiv : pg.stride % 16 = 0)
    (hoffLe : off ≤ (pg.stride - slotStride pSc) / 16) (hStrLe : slotStride pSc ≤ pg.stride)
    (hNoWrap : pg.storage.toNat + pIdx * pg.stride + 16 * off < 2 ^ 64)
    (hbsLen : bs1.length = pg.stride + 1) (hbs0 : bs1.getD 0 0#8 = 0#8)
    (hbsOff : bs1.getD (16 * off) 0#8 = 0#8) (hbsEnd : bs1.getD pg.stride 0#8 = 0#8)
    (hpc : s.pc = rawPl26.base + allocSlotOff_enframe_idx) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 pIdx) (hx4 : s.readReg64 .x4 = pg.storage)
    (hw5 : s.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4))
    (hx6 : s.readReg64 .x6 = 0#64) (hx8 : s.readReg64 .x8 = pg.slotEnd pIdx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    let slotBase := pg.slotStart pIdx - 4#64
    let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
    let u16Off := BitVec.ofNat 16 ((mb.toNat - pg.storage.toNat) / 16)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_enframe_fin) s ((slotBase ↦ₛ bs1) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = mb ∧ sf.readReg32 .x1 = BitVec.ofNat 32 pIdx ∧
        (sf.readReg32 .x6 &&& 0x1f#32 = 0#32) ∧
        (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → sf.readReg64 r = s.readReg64 r) ∧
        ∃ bs2 : List (BitVec 8),
          bs2.length = pg.stride + 1 ∧ bs2.getD 0 0#8 = 0#8 ∧ bs2.getD (16 * off) 0#8 = 0#8 ∧
          bs2.getD (16 * off + 1) 0#8 = BitVec.ofNat 8 pIdx ∧
          bs2.getD (16 * off + 2) 0#8 = (unpack16 u16Off).getD 0 0#8 ∧
          bs2.getD (16 * off + 3) 0#8 = (unpack16 u16Off).getD 1 0#8 ∧
          bs2.getD pg.stride 0#8 = 0#8 ∧ P_f = ((slotBase ↦ₛ bs2) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro slotBase mb u16Off
  have hSumLe : slotStride pSc + 16 * off ≤ pg.stride := by omega
  let rsv := pg.stride - slotStride pSc - 16 * off
  have hSlotEndEq : pg.slotEnd pIdx = pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) := rfl
  obtain ⟨hIdx8, hIdx32, hLdIdx32⟩ := rsv_idx_scalars hpIdx31
  have hU16 : BitVec.setWidth 16 (BitVec.setWidth 32 ((mb - pg.storage) >>> 4)) = u16Off :=
    rsv_u16_scalar pg.storage (pIdx * pg.stride) off hNoWrap
  have ⟨hEndSub, hSub32, hRsvZero, hRsvPos⟩ :=
    rsv_sub_scalars (pg.slotStart pIdx) pg.stride off (slotStride pSc) hpStrLo hSumLe hStrHi
  rw [← hSlotEndEq] at hEndSub hRsvPos
  refine (split_fold_rsv_hdr (pg.slotStart pIdx) bs1 off (BitVec.ofNat 8 pIdx) u16Off
    (by omega)).elim fun bOld h => h.elim fun uOld h => h.elim fun RestHdr
      ⟨hSpHdr, hFdHdr, hLenA, hGA0, hGAOff, hGA1, hGA2, hGA3, hGAEnd⟩ => ?_
  let bs_a := replaceSlice bs1 (16 * off + 1) ([BitVec.ofNat 8 pIdx] ++ unpack16 u16Off)
  have hLenA' : bs_a.length = pg.stride + 1 := hLenA.trans hbsLen
  have hsi : bs1.length - 1 = pg.stride := by omega
  have hHdrFold : (((mb - 3#64) ↦₈ BitVec.ofNat 8 pIdx) ∗
      ((mb - 2#64) ↦₁₆ BitVec.setWidth 16 (BitVec.setWidth 32 ((mb - pg.storage) >>> 4))) ∗
      RestHdr ∗ Frame) = ((slotBase ↦ₛ bs_a) ∗ Frame) := by
    rw [hU16]
    have hAssoc : (((mb - 3#64) ↦₈ BitVec.ofNat 8 pIdx) ∗ ((mb - 2#64) ↦₁₆ u16Off) ∗ RestHdr ∗ Frame) =
        ((((mb - 3#64) ↦₈ BitVec.ofNat 8 pIdx) ∗ ((mb - 2#64) ↦₁₆ u16Off) ∗ RestHdr) ∗ Frame) := by ac_rfl
    rw [hAssoc]; exact congrArg (· ∗ Frame) hFdHdr
  dsimp only [allocSlotOff_enframe_idx, allocSlotOff_enframe_fin] at hpc ⊢
  conv => arg 4; dsimp only [slotBase]; rw [hSpHdr]; simp only [sepConj_assoc]
  iterate 2 wp_step
  wp_str8_cl m1 hm1 hcl hcl1
  iterate 2 wp_step
  wp_str16_cl m2 hm2 hcl1 hcl2
  wp_step
  have hperm := hm2.trans hm1
  wp_step
  wp_if hbeq
  · refine SepWP.done rfl (by simp [hrun])
      ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
       by dsimp [mb]; simp [hx0], by simp [State.readReg32]; exact hIdx32, by simp [State.readReg32, hx6],
       fun r hr1 hr3 hr4 hr5 _ => by
         simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_setMem,
           State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr3,
           State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5],
       bs_a, hLenA', by rw [hGA0, hbs0], by rw [hGAOff, hbsOff], hGA1, hGA2, hGA3,
       by rw [← hsi, hGAEnd, hsi, hbsEnd], by simpa only [mb] using hHdrFold⟩
  · refine SepWP.seq (mid := rawPl26.base + allocSlotOff_rsv_neg)
      (Mid := fun s1 P1 =>
        (rsv ≠ 0 ∧ s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s1.mem ∧
          s1.readReg64 .x0 = mb ∧ s1.readReg64 .x5 = BitVec.zeroExtend 64 (BitVec.ofNat 32 rsv) ∧
          s1.readReg64 .x8 = pg.slotEnd pIdx ∧
          (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → s1.readReg64 r = s.readReg64 r)) ∧
        P1 = ((slotBase ↦ₛ bs_a) ∗ Frame)) ?_ ?_
    · refine SepWP.done rfl (by simp [hrun])
        ⟨⟨fun hr0 => ?_, by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]), hcl2, by dsimp [mb]; simp [hx0],
          by simp only [State.readReg32, BitVec.truncate] at hw5 ⊢
             simp [show pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) = pg.slotEnd pIdx from rfl,
               hEndSub, hw5]
             exact congrArg (BitVec.setWidth 64) (by simpa using hSub32),
          by simp [hx8],
          fun r hr1 hr3 hr4 hr5 => by
            simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_setMem,
              State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr3,
              State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5]⟩,
         by simpa only [mb] using hHdrFold⟩
      apply hbeq; simp only [State.readReg32, BitVec.truncate] at hw5 ⊢
      rw [show pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) = pg.slotEnd pIdx from rfl,
          hEndSub, show Reg.gpr 5#5 = Reg.x5 from rfl, hw5]
      exact beq_iff_eq.mp (hRsvZero hr0)
    · intro s1 P1 hpc1 hrun1 ⟨⟨hr0, hsp1, hal1, hpsp1, hcl_1, hx0_1, hx5_1, hx8_1, hregs1⟩, hP1⟩
      dsimp only [allocSlotOff_rsv_neg] at hpc1
      have hr16 : 16 ≤ rsv := by dsimp [rsv] at hr0 ⊢; omega
      have ⟨_, hSleF, hRsvAddr⟩ := hRsvPos hr16; subst hP1
      refine (split_fold_rsv_tail (pg.slotStart pIdx) pg.stride off rsv bs_a hr16
        (by dsimp [rsv]; omega) hStrHi (by omega)).elim fun bRsv h => h.elim fun bEnd5 h =>
          h.elim fun uEnd4 h => h.elim fun RestTail ⟨hSpTail, hFdTail, hLen2, hG2Low, hG2End⟩ => ?_
      let bs2 := replaceSlice (replaceSlice bs_a (pg.stride - rsv) [0#8])
        (pg.stride - 5) ([0#8] ++ unpack32 (BitVec.ofNat 32 rsv))
      let endP := pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4)
      let rsvEval := endP +
        BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 (pg.stride - slotStride pSc - 16 * off))
      have hRsvEvalEq : rsvEval = pg.slotStart pIdx - 4#64 + BitVec.ofNat 64 (pg.stride - rsv) := by
        dsimp only [rsvEval, endP, rsv] at hRsvAddr ⊢
        simpa [GroupDesc.slotEnd, BitVec.zero_sub] using hRsvAddr
      have hTailPre : ((slotBase ↦ₛ bs_a) ∗ Frame) =
          ((rsvEval ↦₈ bRsv) ∗ ((endP - 5#64) ↦₈ bEnd5) ∗
           ((endP - 4#64) ↦₃₂ uEnd4) ∗ RestTail ∗ Frame) := by
        dsimp only [slotBase, endP]; rw [hRsvEvalEq, hSpTail]; simp only [sepConj_assoc]
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_rsv_ldb)
        (Mid := fun s2 P2 =>
          (s2.sp = s.sp ∧ s2.spAligned = s.spAligned ∧ RawSlotPureStatePres s s2 ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s2.mem ∧
            s2.readReg64 .x0 = mb ∧ s2.readReg64 .x6 = 160#64 ∧
            (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → s2.readReg64 r = s.readReg64 r)) ∧
          P2 = ((slotBase ↦ₛ bs2) ∗ Frame)) ?_ ?_
      · dsimp only [allocSlotOff_rsv_ldb]
        conv => arg 4; rw [hTailPre]; dsimp only [endP]
        iterate 2 wp_step
        wp_str8_cl m3 hm3 hcl_1 hcl3
        wp_step
        simp only [wp_norm, arm64_norm, addr_norm]
        rw [show (BitVec.ofNat 32 rsv).sle 4#32 = false from hSleF]
        simp only [Bool.false_eq_true, ite_false]
        wp_str8_cl m4 hm4 hcl3 hcl4
        wp_step
        wp_str32_cl m5 hm5 hcl4 hcl5
        have hpermTail := hm5.trans (hm4.trans hm3)
        refine SepWP.done rfl (by simp [hrun1])
          ⟨⟨hsp1, by simpa [State.spAligned] using hal1,
            hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hpermTail]),
            hcl5, by simp [hx0_1], by simp,
            fun r hr1 hr3 hr4 hr5 hr6 => by
              simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_setMem,
                State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr1]
              exact hregs1 r hr1 hr3 hr4 hr5⟩, ?_⟩
        change ((rsvEval ↦₈ 0#8) ∗ ((endP - 5#64) ↦₈ 0#8) ∗
          ((endP - 4#64) ↦₃₂ BitVec.ofNat 32 rsv) ∗ RestTail ∗ Frame) = _
        dsimp only [slotBase, endP]; rw [hRsvEvalEq]
        have hAssoc : (((pg.slotStart pIdx - 4#64 + BitVec.ofNat 64 (pg.stride - rsv)) ↦₈ 0#8) ∗
            ((pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) - 5#64) ↦₈ 0#8) ∗
            ((pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) - 4#64) ↦₃₂ BitVec.ofNat 32 rsv) ∗
            RestTail ∗ Frame) =
            ((((pg.slotStart pIdx - 4#64 + BitVec.ofNat 64 (pg.stride - rsv)) ↦₈ 0#8) ∗
              ((pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) - 5#64) ↦₈ 0#8) ∗
              ((pg.slotStart pIdx + BitVec.ofNat 64 (pg.stride - 4) - 4#64) ↦₃₂ BitVec.ofNat 32 rsv) ∗
              RestTail) ∗ Frame) := by ac_rfl
        rw [hAssoc]; exact congrArg (· ∗ Frame) hFdTail
      · intro s2 P2 hpc2 hrun2 ⟨⟨hsp2, hal2, hpsp2, hcl_2, hx0_2, hx6_2, hregs2⟩, hP2⟩
        dsimp only [allocSlotOff_rsv_ldb] at hpc2; subst hP2
        have hB2Idx : bs2.getD (16 * off + 1) 0#8 = BitVec.ofNat 8 pIdx := by
          rw [hG2Low _ (by omega), hGA1]
        refine (split_fold_mb3 (pg.slotStart pIdx) bs2 off (BitVec.ofNat 8 pIdx)
          (by rw [show bs2.length = pg.stride + 1 from hLen2]; omega)).elim fun Rest3 ⟨hSp3, _, _, _, _⟩ => ?_
        conv => arg 4; dsimp only [slotBase]; rw [hSp3, hB2Idx]; simp only [sepConj_assoc]
        wp_sym_steps 1
        refine SepWP.done rfl (by simp [hrun2])
          ⟨by simp [hrun2], hsp2, by simpa [State.spAligned] using hal2, hpsp2,
           by simp [hx0_2], by simp [State.readReg32], by simp [State.readReg32, hx6_2],
           fun r hr1 hr3 hr4 hr5 hr6 => by
             simp only [State.readReg64_setPC, State.readReg64_writeReg64_ne _ _ _ _ hr1]
             exact hregs2 r hr1 hr3 hr4 hr5 hr6,
           bs2, hLen2, by rw [hG2Low _ (by omega), hGA0, hbs0], by rw [hG2Low _ (by omega), hGAOff, hbsOff],
           hB2Idx, by rw [hG2Low _ (by omega), hGA2], by rw [hG2Low _ (by omega), hGA3],
           by rw [hG2End, ← hsi, hGAEnd, hsi, hbsEnd],
           by dsimp only [slotBase]; rw [hSp3, hB2Idx]; simp only [sepConj_assoc]⟩

end CaseStudies.AlloyRlp.Proofs.Raw
