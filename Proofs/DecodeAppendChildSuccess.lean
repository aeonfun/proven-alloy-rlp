module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildShape
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Every successful u64 child executes a complete actual append iteration
when the existing vector has room. No canonical-wire premise is supplied:
the two fast-path shapes are derived from the reviewed decoder result. -/
theorem appendCore_child_success_pure [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (value consumed : Nat) (p vec data : BitVec 64)
    (capacity length : Nat) (hd : decodeU64 bytes = .ok (value, consumed))
    (hroom : length < capacity) (hcap : capacity < 2^64) (hb : bytes.length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) s0
      (appendRawVec vec data capacity length ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ inputBytes p bytes ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 (bytes.drop consumed).length ∧
        appendItemStable s0 sf)
        (appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗
          inputBytes p bytes ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value))) := by
  have hshape := appendU64SuccessShape_of_decode bytes value consumed hd
  cases hshape with
  | small value suffix hv =>
    have hdrop : (appendSmallWire value ++ suffix).drop 1 = suffix := by
      unfold appendSmallWire
      split <;> simp
    rw [hdrop]
    exact appendCore_small_item_pure s0 value suffix p vec data capacity length hv hroom hcap
      hb hpc hrun hsp hx2 hx8
  | integer first digit digits suffix hp hw hz hc =>
    have hdrop : (first :: digit :: (digits ++ suffix)).drop (2 + digits.length) = suffix := by
      rw [show 2 + digits.length = (digits.length + 1) + 1 by omega]
      simp only [List.drop_succ_cons, List.drop_append, List.drop_length, List.nil_append,
        Nat.sub_self, List.drop_zero]
    rw [hdrop]
    refine SepWP.done_sepPost
      (appendCore_integer_item_pure s0 first digit digits suffix p vec data capacity length
        hp hw hz hc hroom hcap hb hpc hrun hsp hx2 hx8)
      (F := emp) (by rw [sepConj_emp]; sep_frame) ?_ ?_
    · intro sf _ _ hf; exact hf
    · rw [sepConj_emp]; exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
