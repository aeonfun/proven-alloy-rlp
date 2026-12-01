module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Both actual push continuations, before and after a growth call. The
decoded value is arbitrary; its canonical decoding is a separate obligation.
Exactly the next u64 word and the length field change. -/
theorem appendCore_push [RlpTierCHeapPlaced] (grown : Bool) (s0 : State)
    (vec data cursor : BitVec 64) (capacity length remaining value : Nat)
    (hpc : s0.pc = tchPl0.base + (if grown then 524#64 else 396#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hb : remaining < 2^64) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : grown = true → s0.readReg64 .x21 = vec)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (appendRawVec vec data capacity length ∗
        ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value))) := by
  have hoff : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_bits
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  wp_conv_pre => rw [memRegion_eight]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim; intro oldWord
  cases grown <;> by_cases hz : remaining = 0
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    simp only [Bool.false_eq_true, true_implies, reduceCtorEq] at hx21
    simp only [Reg.x21] at hx21
    have hguard : (BitVec.ofNat 64 remaining == 0#64) = decide (remaining = 0) := by
      by_cases hr : remaining = 0
      · simp [hr]
      · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
        simp [hr, hnz]
    simp only [hz, decide_true, decide_false] at hguard
    simp only [hz, ↓reduceIte]
    simp only [Reg.x2, Reg.x20, Reg.x22] at hx2 hx20 hx22
    unfold appendRawVec appendItemStable MallocngProcPreserved
    first | (wp_steps 6; wp_done) | (wp_steps 7; wp_done)

end CaseStudies.AlloyRlp.Proofs
