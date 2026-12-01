module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact count dispatch to the real nested construction when the actual
selected count fits a nested group. The caller heap remains unchanged. -/
theorem raw_slot_count_to_nested [RlpRawPlaced]
    (s : State) (sc cnt : Nat) (P : SepProp)
    (hsc : sc < 48) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hc1 : cnt = 1 → 9 ≤ sc)
    (hNested : Cost.cntBump sc cnt * slotStride sc + 16 ≤ 2048)
    (hpc : s.pc = rawPl26.base + allocSlotOff_cnt_join) (hrun : s.status = .Running)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc)) (hx4 : s.readReg64 .x4 = 4096#64) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_nested) s P
      (fun sf Q => ∃ cnt', cnt' = Cost.cntBump sc cnt ∧ ValidNestedCnt sc cnt' ∧
        sf.mem = s.mem ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc) ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt' ∧ sf.readReg64 .x28 = BitVec.ofNat 64 cnt' ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x28 → sf.readReg64 r = s.readReg64 r) ∧
        Q = P) := by
  refine raw_slot_count_dispatch_exact (rawPl26.base + allocSlotOff_nested) s sc cnt P hsc hlo hhi hprod h25 hsm hc1
    hpc hrun hx20 hx24 hx4 ?_ ?_
  · intro cnt' sn hp hr hm hs ha hps he hv h0 h20 h28 hregs
    exact SepWP.done hp hr ⟨cnt', he, hv, hm, hs, ha, hps, h0, h20, h28, hregs, rfl⟩
  · intro cnt' sr _ _ _ _ _ _ he _ _ hgt
    rw [he] at hgt
    omega

end CaseStudies.AlloyRlp.Proofs.Raw
