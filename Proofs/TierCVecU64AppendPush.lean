module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual non-growing word insertion in decode_append: load the current
allocation pointer, update length, store the arbitrary decoded u64, and branch
to the next item or success tail. The RawVec lives at the real x2 address. -/
theorem tierCVecU64_append_push [RlpTierCHeapPlaced] (s0 : State)
    (vec cursor data value : BitVec 64) (capacity length remaining : Nat)
    (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx20 : s0.readReg64 .x20 = value)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec cursor data capacity length remaining ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ tierCU64AppendStable s0 sf)
        (tierCU64AppendLocals s0.sp vec cursor data capacity (length + 1) remaining ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) := by
  have hoff : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hguard : (BitVec.ofNat 64 remaining == 0#64) = decide (remaining = 0) := by
    by_cases hz : remaining = 0
    · simp [hz]
    · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
      simp [hz, hnz]
  simp only [Reg.x2, Reg.x20, Reg.x22] at hx2 hx20 hx22
  wp_conv_pre => rw [memRegion_eight]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro oldWord
  unfold tierCU64AppendLocals tierCU64AppendStable MallocngProcPreserved
  by_cases hz : remaining = 0
  all_goals
    simp only [hz, ↓reduceIte, decide_true, decide_false] at hguard ⊢
    wp_steps
    wp_done

/-- Actual resumed insertion after grow_one returns: restore both live
pointers from callee-saved registers, load the relocated allocation, and
perform the same length/store/loop branch. -/
theorem tierCVecU64_append_after_grow [RlpTierCHeapPlaced] (s0 : State)
    (out vec data value : BitVec 64) (length remaining : Nat)
    (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl0.base + 516#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = value)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx23 : s0.readReg64 .x23 = out) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (((vec + 8#64) ↦₆₄ data) ∗ ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x0 = out ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (((vec + 8#64) ↦₆₄ data) ∗ ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (length + 1)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) := by
  have hoff : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hguard : (BitVec.ofNat 64 remaining == 0#64) = decide (remaining = 0) := by
    by_cases hz : remaining = 0
    · simp [hz]
    · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
      simp [hz, hnz]
  simp only [Reg.x20, Reg.x21, Reg.x22, Reg.x23] at hx20 hx21 hx22 hx23
  wp_conv_pre => rw [memRegion_eight]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro oldWord
  unfold CalleeSavedPreserved MallocngProcPreserved
  by_cases hz : remaining = 0
  all_goals
    simp only [hz, ↓reduceIte, decide_true, decide_false] at hguard ⊢
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
