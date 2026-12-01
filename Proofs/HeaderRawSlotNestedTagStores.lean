module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedReserveStores
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6b

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual nested tag updates, metadata maplen clear and zero-loop setup.
Every real store retains exact permissions/physical budget, all other slot
bytes, the metadata word and the complete caller frame. -/
theorem raw_slot_nested_tag_stores [RlpRawPlaced]
    (s : State) (pIdx off cnt' : Nat) (m : BitVec 64) (pg : GroupDesc)
    (bs2 : List (BitVec 8)) (Frame : SepProp)
    (hpIdx31 : pIdx ≤ 31) (_hcnt32 : cnt' ≤ 32) (hlen : 16 * off + 2 ≤ bs2.length)
    (hpc : s.pc = rawPl26.base + allocSlotOff_enframe_fin) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
    (hw1 : s.readReg32 .x1 = BitVec.ofNat 32 pIdx)
    (hw6 : s.readReg32 .x6 &&& 0x1f#32 = 0#32)
    (hx19 : s.readReg64 .x19 = m)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    let slotBase := pg.slotStart pIdx - 4#64
    let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
    let bTag := BitVec.ofNat 8 ((6 <<< 5) ||| pIdx)
    let bs3 := replaceSlice bs2 (16 * off + 1) [bTag]
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_zero_loop) s
      (((m + 32#64) ↦₆₄ 0#64) ∗ (slotBase ↦ₛ bs2) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = mb ∧ sf.readReg64 .x1 = mb + 12#64 ∧
        sf.readReg32 .x2 = 0#32 ∧ sf.readReg32 .x3 = BitVec.ofNat 32 (cnt' + 1) ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
        bs3.length = bs2.length ∧ bs3.getD (16 * off + 1) 0#8 = bTag ∧
        (∀ idx, idx ≠ 16 * off + 1 → bs3.getD idx 0#8 = bs2.getD idx 0#8) ∧
        P_f = (((m + 32#64) ↦₆₄ 0#64) ∗ (slotBase ↦ₛ bs3) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro slotBase mb bTag bs3
  refine (split_fold_mb3 (pg.slotStart pIdx) bs2 off bTag hlen).elim
    fun Rest3 ⟨hSp3, hFd3, hLen3, hGTag, hGOut⟩ => ?_
  dsimp only [allocSlotOff_enframe_fin, allocSlotOff_zero_loop] at hpc ⊢
  conv => arg 4; dsimp only [slotBase]; rw [hSp3]; simp only [sepConj_assoc]
  iterate 3 wp_step
  wp_str8_cl m1 hm1 hcl hcl1
  iterate 4 wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  iterate 3 wp_step
  wp_str8_cl m3 hm3 hcl2 hcl3
  have hperm := hm3.trans (hm2.trans hm1)
  refine SepWP.done rfl (by simp [hrun])
    ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
     by dsimp [mb]; simp [hx0], by dsimp [mb]; simp, by simp [State.readReg32], by simp [State.readReg32]; bv_omega,
     fun r hr1 hr2 hr3 hr4 => by
       simp only [State.readReg64_setPC, State.readReg64_setMem,
         State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr2,
         State.readReg64_writeReg64_ne _ _ _ _ hr3, State.readReg64_writeReg64_ne _ _ _ _ hr4],
     hLen3, hGTag, hGOut, ?_⟩
  dsimp only [bTag] at hFd3 ⊢
  have hfin := fin_b3_scalars (m31 := 133143986207#64) (mC0 := 18446743803126611904#64)
    hpIdx31 (s.readReg64 (Reg.gpr 1#5)) (s.readReg64 (Reg.gpr 6#5)) hw1 hw6 rfl rfl
  have hinner (x : BitVec 64) :
      BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& 31#64 =
        BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& 133143986207#64 := by bv_robdd
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate] at hfin ⊢
  rw [hinner, hfin]
  dsimp only [slotBase, mb] at hFd3 ⊢
  have hAssoc : (((m + 32#64) ↦₆₄ 0#64) ∗ ((mb - 3#64) ↦₈ bTag) ∗ Rest3 ∗ Frame) =
      (((m + 32#64) ↦₆₄ 0#64) ∗ (((mb - 3#64) ↦₈ bTag) ∗ Rest3) ∗ Frame) := by ac_rfl
  rw [hAssoc, hFd3]

end CaseStudies.AlloyRlp.Proofs.Raw
