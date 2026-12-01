module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- Every malformed nonempty u64 child follows a proved actual path through
the common append error cutpoint. Earlier appended values and vector storage
remain in the separation frame; no allocation is performed on these paths. -/
theorem appendCore_child_error_pure [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p : BitVec 64) (e : DecodeError)
    (hn : bytes ≠ []) (hd : decodeU64 bytes = .error e)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 32 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
        inputBytes p bytes ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (appendChildErrorPost s0 p bytes e) := by
  have hshape := appendU64ErrorShape_of_decode bytes e hn hd
  cases hshape with
  | zero tail =>
    apply SepWP.pure_elim
    intro hcl
    rw [append_item_zero_model] at hd
    have he := Except.error.inj hd
    cases he
    exact appendCore_fast_error_refine s0 p (0 :: tail) (.header .leadingZero) 1 (by decide) rfl
      (appendCore_item_zero_pure s0 p tail hpc hrun hsp hx8 hx19)
  | single digit tail hdigit =>
    apply SepWP.pure_elim
    intro hcl
    rw [append_item_81_noncanonical_model digit tail hdigit] at hd
    have he := Except.error.inj hd
    cases he
    exact appendCore_fast_error_refine s0 p (129 :: digit :: tail) (.header .nonCanonicalSingleByte)
      3 (by decide) rfl
      (appendCore_item_81_noncanonical_pure s0 p digit tail hdigit hb hpc hrun hsp hx8)
  | leading first tail hp hfit =>
    apply SepWP.pure_elim
    intro hcl
    rw [append_item_leading_zero_model first tail hp hfit] at hd
    have he := Except.error.inj hd
    cases he
    exact appendCore_fast_error_refine s0 p (first :: 0 :: tail) (.header .leadingZero)
      1 (by decide) rfl
      (appendCore_item_leading_zero_pure s0 first tail p hp hfit hb hpc hrun hsp hx8 hx19)
  | slow first tail hf =>
    exact appendCore_child_slow_pure s0 first tail p e hf hd hb hptr hfloor hpc hrun hsp hx8

end CaseStudies.AlloyRlp.Proofs
