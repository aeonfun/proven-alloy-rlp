module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedOffset
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6b

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual nested offset-zero/nonzero branch and all three real offset
marker stores. The parent descriptor and all untouched slot bytes survive,
with exact permissions, physical budget and caller-state preservation. -/
theorem raw_slot_nested_offset_stores [RlpRawPlaced]
    (s : State) (pSc pIdx off : Nat) (pg : GroupDesc) (bs : List (BitVec 8)) (Frame : SepProp)
    (hpStrLo : 16 ≤ slotStride pSc) (hStrLe : slotStride pSc ≤ pg.stride)
    (hStrHi : pg.stride ≤ 65524) (hoffLe : off ≤ (pg.stride - slotStride pSc) / 16)
    (hbsLen : bs.length = pg.stride + 1)
    (hbs0 : bs.getD 0 0#8 = 0#8) (hbsEnd : bs.getD pg.stride 0#8 = 0#8)
    (hpc : s.pc = rawPl26.base + allocSlotOff_enframe_off_done) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = pg.slotStart pIdx)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 pIdx)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 off)
    (hx4 : s.readReg64 .x4 = pg.storage)
    (hw5 : s.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4))
    (hx6 : s.readReg64 .x6 = 0#64)
    (hx7 : s.readReg64 .x7 = pg.metaPtr)
    (hx8 : s.readReg64 .x8 = pg.slotEnd pIdx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    let slotBase := pg.slotStart pIdx - 4#64
    let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_enframe_idx) s
      ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = mb ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        sf.readReg64 .x4 = pg.storage ∧
        sf.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        sf.readReg64 .x6 = 0#64 ∧
        sf.readReg64 .x8 = pg.slotEnd pIdx ∧
        (∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
        ∃ bs1 : List (BitVec 8),
          bs1.length = pg.stride + 1 ∧
          bs1.getD 0 0#8 = 0#8 ∧
          bs1.getD (16 * off) 0#8 = 0#8 ∧
          bs1.getD pg.stride 0#8 = 0#8 ∧
          P_f = ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs1) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro slotBase mb
  dsimp only [allocSlotOff_enframe_off_done, allocSlotOff_enframe_idx] at hpc ⊢
  rcases Nat.eq_or_lt_of_le (Nat.zero_le off) with rfl | hoffPos
  · wp_sym_steps
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
       by simp [hx0, mb], by simp [hx1], by simp [hx4],
       by simp [State.readReg32]; exact hw5, by simp [hx6], by simp [hx8],
       fun r _ _ _ => by simp, bs, hbsLen, hbs0, by simpa using hbs0, hbsEnd, rfl⟩
  · have ⟨hcbz, htr16, hsx1⟩ := step_off_scalars hoffPos (by omega)
    refine (split_fold_step_off (pg.slotStart pIdx) bs off hoffPos (by omega) (by omega)).elim
      fun b1 h => h.elim fun bOff h => h.elim fun u2 h => h.elim fun Rest
        ⟨hSp, hFd, hLen1, hG0, hGOff, hGEnd⟩ => ?_
    have hsx2 : BitVec.signExtend 64 (BitVec.ofNat 32 off <<< 4) = BitVec.ofNat 64 (16 * off) := by
      simpa using hsx1
    have hPreEq : ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs) ∗ Frame) =
        ((pg.metaPtr ↦₆₄ pg.prev) ∗ ((pg.metaPtr + 8#64) ↦₆₄ pg.next) ∗
         ((pg.metaPtr + 16#64) ↦₆₄ pg.mem) ∗ ((pg.metaPtr + 24#64) ↦₃₂ pg.availMask) ∗
         ((pg.metaPtr + 28#64) ↦₃₂ pg.freedMask) ∗ ((pg.metaPtr + 32#64) ↦₆₄ pg.packedWord) ∗
         ((pg.slotStart pIdx - 3#64) ↦₈ b1) ∗ ((pg.slotStart pIdx - 2#64) ↦₁₆ u2) ∗
         ((pg.slotStart pIdx + BitVec.ofNat 64 (16 * off) - 4#64) ↦₈ bOff) ∗ Rest ∗ Frame) := by
      dsimp only [slotBase, mb] at hSp ⊢
      rw [GroupDesc.metaBytes_pointsTo, hSp]; ac_rfl
    conv => arg 4; rw [hPreEq]
    iterate 3 wp_step
    wp_str8_cl m1 hm1 hcl hcl1
    wp_str16_cl m2 hm2 hcl1 hcl2
    wp_step
    have hsx2' : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 off) <<< 4) =
        BitVec.ofNat 64 (16 * off) := by
      have ht : BitVec.truncate 32 (BitVec.ofNat 64 off) = BitVec.ofNat 32 off := by bv_omega
      rw [ht]; exact hsx2
    wp_str8_cl m3 hm3 hcl2 hcl3
    wp_steps
    have hperm := hm3.trans (hm2.trans hm1)
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
       by dsimp [mb]; simp [hsx2], by simp [hx1], by simp [GroupDesc.storage],
       by simp [State.readReg32]; exact hw5, by simp [hx6], by simp [hx8], ?_,
       _, by omega, by rw [hG0, hbs0], hGOff,
       by have hsi : bs.length - 1 = pg.stride := by omega
          rw [← hsi, hGEnd, hsi, hbsEnd], ?_⟩
    · intro r hr0 hr3 hr4
      simp only [State.readReg64_setPC, State.readReg64_setMem,
        State.readReg64_writeReg64_ne _ _ _ _ hr0,
        State.readReg64_writeReg64_ne _ _ _ _ hr3,
        State.readReg64_writeReg64_ne _ _ _ _ hr4]
    · rw [GroupDesc.metaBytes_pointsTo]
      dsimp only [slotBase, mb] at hFd ⊢
      rw [← hFd]; ac_rfl

end CaseStudies.AlloyRlp.Proofs.Raw
