module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedLoad
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual nested parent-slot offset selection, including both existing
marker cases and mask reduction. All bytes, caller state, permissions and
physical budget survive; the returned offset satisfies the exact slack bound. -/
theorem raw_slot_nested_enframe_off [RlpRawPlaced]
    (s : State) (pSc pIdx : Nat) (pg : GroupDesc) (bs : List (BitVec 8)) (Frame : SepProp)
    (hpIdx31 : pIdx ≤ 31)
    (hpStrLo : 16 ≤ slotStride pSc) (hStrLe : slotStride pSc ≤ pg.stride)
    (hStrHi : pg.stride ≤ 65524)
    (hbsLen : bs.length = pg.stride + 1) (hbs0 : bs.getD 0 0#8 = 0#8)
    (hpc : s.pc = rawPl26.base + allocSlotOff_enframe_hdr) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 pIdx)
    (hx3 : s.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4))
    (hw5 : s.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4))
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 pg.stride)
    (hx7 : s.readReg64 .x7 = pg.metaPtr) :
    let slotBase := pg.slotStart pIdx - 4#64
    let Pre := (pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs) ∗ Frame
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_enframe_off_done) s Pre
      (fun sf P_f =>
        ∃ off : Nat, off ≤ (pg.stride - slotStride pSc) / 16 ∧
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          sf.readReg64 .x0 = pg.slotStart pIdx ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
          sf.readReg64 .x2 = BitVec.ofNat 64 off ∧
          sf.readReg64 .x4 = pg.storage ∧
          sf.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
          sf.readReg64 .x6 = 0#64 ∧
          sf.readReg64 .x7 = pg.metaPtr ∧
          sf.readReg64 .x8 = pg.slotEnd pIdx ∧
          (∀ r, r ≠ .x0 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x8 →
            r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = Pre)
      (fun _ => ⌜False⌝) := by
  intro slotBase Pre
  have hsx1 := sbfm_sxtw_ofNat (by omega : pIdx ≤ 65536) (BitVec.ofNat 64 pIdx)
    (setWidth32_ofNat64 (by omega))
  have hSlack := enframe_slack_eq hpStrLo hStrLe hStrHi
  have hStart := enframe_slotStart_eq pg pIdx
  have hEnd := enframe_slotEnd_eq pg pIdx (by omega) hStrHi
  refine (split_slot_first4 (pg.slotStart pIdx) bs (by omega) hbs0 Frame).elim fun u2 hSlotSplit => ?_
  have hMetaSplit : ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs) ∗ Frame) =
      ((pg.metaPtr ↦₆₄ pg.prev) ∗ ((pg.metaPtr + 8#64) ↦₆₄ pg.next) ∗
       ((pg.metaPtr + 16#64) ↦₆₄ pg.mem) ∗ ((pg.metaPtr + 24#64) ↦₃₂ pg.availMask) ∗
       ((pg.metaPtr + 28#64) ↦₃₂ pg.freedMask) ∗ ((pg.metaPtr + 32#64) ↦₆₄ pg.packedWord) ∗
       ((pg.slotStart pIdx - 4#64) ↦₈ 0#8) ∗ ((pg.slotStart pIdx - 3#64) ↦₈ bs.getD 1 0#8) ∗
       ((pg.slotStart pIdx - 2#64) ↦₁₆ u2) ∗ (pg.slotStart pIdx ↦ₛ bs.drop 4) ∗ Frame) := by
    dsimp only [slotBase]
    rw [GroupDesc.metaBytes_pointsTo, hSlotSplit]; simp only [sepConj_assoc]
  let slack := BitVec.ofNat 64 (pg.stride - slotStride pSc)
  dsimp only [allocSlotOff_enframe_hdr, allocSlotOff_enframe_off_done] at hpc ⊢
  refine SepWP.seq (mid := rawPl26.base + (words_insn_off% blk08Words 0x385fc006#32))
    (Mid := fun s1 P1 =>
      (∃ w2 : BitVec 32, w2 &&& 255#32 = w2 ∧
        s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧
        s1.readReg64 .x0 = pg.slotStart pIdx ∧
        s1.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        s1.readReg64 .x2 = BitVec.zeroExtend 64 w2 ∧
        s1.readReg64 .x3 = slack ∧
        s1.readReg64 .x4 = pg.storage ∧
        s1.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        s1.readReg64 .x7 = pg.metaPtr ∧
        s1.readReg64 .x8 = pg.slotEnd pIdx ∧
        s1.readReg64 .x9 = slack >>> 4 ∧
        (∀ r, r ≠ .x0 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x6 → r ≠ .x8 →
          r ≠ .x9 → s1.readReg64 r = s.readReg64 r)) ∧
      P1 = Pre) ?_ ?_
  · by_cases hb1 : bs.getD 1 0#8 = 0#8
    · conv => arg 4; dsimp only [Pre]; rw [hMetaSplit]
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun])
        ⟨⟨s.readReg32 .x2 &&& 255#32, and255_idem _, by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp [hx1], by simp [State.readReg32], by simp [slack],
          by simp [GroupDesc.storage], by simp [State.readReg32]; exact hw5, by simp [hx7],
          by simp, by simp [slack], ?_⟩,
         by dsimp only [Pre]; rw [hMetaSplit]⟩
      intro r hr0 hr2 hr3 hr4 hr6 hr8 hr9
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr2,
        State.readReg64_writeReg64_ne _ _ _ _ hr3, State.readReg64_writeReg64_ne _ _ _ _ hr4,
        State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr8,
        State.readReg64_writeReg64_ne _ _ _ _ hr9]
    · have ⟨hcbz1, hcbz2, hcbz3⟩ := cbz8_false_of_ne hb1
      conv => arg 4; dsimp only [Pre]; rw [hMetaSplit]
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun])
        ⟨⟨(u2.zeroExtend 32 + 1#32) &&& 255#32, and255_idem _, by simp,
          by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp [hx1], by simp, by simp [slack], by simp [GroupDesc.storage],
          by simp [State.readReg32]; exact hw5, by simp [hx7],
          by simp, by simp [slack], ?_⟩,
         by dsimp only [Pre]; rw [hMetaSplit]⟩
      intro r hr0 hr2 hr3 hr4 hr6 hr8 hr9
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr2,
        State.readReg64_writeReg64_ne _ _ _ _ hr3, State.readReg64_writeReg64_ne _ _ _ _ hr4,
        State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr8,
        State.readReg64_writeReg64_ne _ _ _ _ hr9]
  · intro s1 P1 hpc1 hrun1
      ⟨⟨w2, hw2, hsp1, hal1, hpsp1, hx0_1, hx1_1, hx2_1, hx3_1, hx4_1, hw5_1,
        hx7_1, hx8_1, hx9_1, hregs1⟩, hP1⟩
    subst hP1
    have ⟨hse_w2, _, _⟩ := mask255_props w2 hw2
    by_cases hgt : (slack >>> 4).ult (BitVec.signExtend 64 w2) = true
    · have ⟨hult2, hw2'_mask⟩ := enframeMaskReduce_eval slack w2 hw2 hgt
      simp only [mvn32_eq] at hult2 hw2'_mask
      have hule_neg := ule_false_of_ult hgt
      have hule_neg_z : (BitVec.setWidth 64 w2).ule (slack >>> 4) = false := by
        rw [← hse_w2]; exact hule_neg
      let x5 := slack >>> 4
      let w7 := ~~~BitVec.setWidth 32 x5
      let x3_3 := ((x5 ||| (slack >>> 5)) ||| ((x5 ||| (slack >>> 5)) >>> 2)) |||
        (((x5 ||| (slack >>> 5)) ||| ((x5 ||| (slack >>> 5)) >>> 2)) >>> 4)
      let w8 := w2 &&& BitVec.setWidth 32 x3_3
      let w2' := if x5.ult (BitVec.setWidth 64 w8) = true then w8 + w7 else w8
      have hoff_le := off_le_of_not_ult (by omega) w2' hw2'_mask hult2
      conv => arg 4; dsimp only [Pre]; rw [hMetaSplit]
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨w2'.toNat, hoff_le, by simp [hrun1], hsp1, by simpa [State.spAligned] using hal1,
         hpsp1, by simp [hx0_1], by simp [hx1_1], by simp [w2', w8, w7, x3_3, x5, slack],
         by simp [hx4_1], by simp [State.readReg32]; exact hw5_1, by simp,
         by simp [hx7_1], by simp [hx8_1], ?_, by dsimp only [Pre]; rw [hMetaSplit]⟩
      intro r hr0 hr2 hr3 hr4 hr6 hr8 hr9 hr10 hr11
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
        State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr10,
        State.readReg64_writeReg64_ne _ _ _ _ hr11]
      exact hregs1 r hr0 hr2 hr3 hr4 hr6 hr8 hr9
    · have hnlt : (slack >>> 4).ult (BitVec.signExtend 64 w2) = false := Bool.eq_false_iff.mpr hgt
      have hule := ule_true_of_not_ult hnlt
      have hule_z : (BitVec.setWidth 64 w2).ule (slack >>> 4) = true := by rw [← hse_w2]; exact hule
      have hoff_le := off_le_of_not_ult (by omega) w2 hw2 hnlt
      conv => arg 4; dsimp only [Pre]; rw [hMetaSplit]
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨w2.toNat, hoff_le, by simp [hrun1], hsp1, by simpa [State.spAligned] using hal1,
         hpsp1, by simp [hx0_1], by simp [hx1_1], by simp [hx2_1], by simp [hx4_1],
         by simp [State.readReg32]; exact hw5_1, by simp, by simp [hx7_1], by simp [hx8_1],
         ?_, by dsimp only [Pre]; rw [hMetaSplit]⟩
      intro r hr0 hr2 hr3 hr4 hr6 hr8 hr9 _ _
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr6]
      exact hregs1 r hr0 hr2 hr3 hr4 hr6 hr8 hr9

end CaseStudies.AlloyRlp.Proofs.Raw
