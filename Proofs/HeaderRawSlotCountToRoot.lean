module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotDispatchExact

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual +820 dispatch reaches +860 whenever its proved count model
selects a root group. This is an internal allocator branch, with the full
caller heap/frame untouched; the final decoder has no branch restriction. -/
theorem raw_slot_count_to_root [RlpRawPlaced]
    (s : State) (sc cnt : Nat) (P : SepProp)
    (hsc : sc < 48) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hc1 : cnt = 1 → 9 ≤ sc)
    (hRoot : 2048 < Cost.cntBump sc cnt * slotStride sc + 16)
    (hpc : s.pc = rawPl26.base + allocSlotOff_cnt_join) (hrun : s.status = .Running)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc)) (hx4 : s.readReg64 .x4 = 4096#64) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_root) s P
      (fun sf Q => ∃ cnt', cnt' = Cost.cntBump sc cnt ∧ 1 ≤ cnt' ∧ cnt' ≤ 32 ∧
        2048 < cnt' * slotStride sc + 16 ∧ cnt' * slotStride sc ≤ 1048575 ∧
        (sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536) ∧
        sf.mem = s.mem ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc) ∧
        sf.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt') ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt' ∧ sf.readReg64 .x28 = BitVec.ofNat 64 cnt' ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → r ≠ .x20 → r ≠ .x28 →
          sf.readReg64 r = s.readReg64 r) ∧ Q = P) := by
  refine raw_slot_count_dispatch_exact (rawPl26.base + allocSlotOff_root) s sc cnt P hsc hlo hhi hprod h25 hsm hc1
    hpc hrun hx20 hx24 hx4 ?_ ?_
  · intro cnt' sn _ _ _ _ _ _ he hv
    have hn := hv.2.2.1
    rw [he] at hn
    omega
  · intro cnt' sr hpcR hrunR hm hs ha hp he hl hh hg hpr h25' h0 h6 h20 h28 hr
    exact SepWP.done hpcR hrunR ⟨cnt', he, hl, hh, hg, hpr, h25', hm, hs, ha, hp,
      h0, h6, h20, h28, hr, rfl⟩

end CaseStudies.AlloyRlp.Proofs.Raw
