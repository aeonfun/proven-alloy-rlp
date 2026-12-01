module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderShortErrors
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderErrorPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Relate existing independent wire-model examples/classifications to the
reviewed typed header failure, rather than assigning machine ordinals to it. -/
theorem nestedChild_header_model_code (bytes : List UInt8) (e : DecodeError) (code : Nat)
    (he : decodeBytesList bytes = .error e)
    (hm : decodeVecU8Result bytes = { error := code }) : e.code = code := by
  exact congrArg HeapResult.error ((nestedChild_header_error_model bytes e he).symm.trans hm)

/-- All literal and short-string child headers, including every canonicality
and truncation failure, match the reviewed model with no wire-shape premise
beyond this internal prefix-class dispatch. -/
theorem pure_nestedChild_header_short_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (e : DecodeError)
    (he : decodeBytesList (first :: tail) = .error e) (hs : first.toNat ≤ 183)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (nestedChildHeaderErrorPost s0 (first :: tail) p out slice e.code) := by
  by_cases hl : first.toNat < 128
  · have hc := nestedChild_header_model_code (first :: tail) e 8 he
      (heapVecU8_literal_model first tail hl)
    exact pure_nestedChild_header_error_index s0 (first :: tail) p out slice e.code 6 (by decide)
      (by simpa only [hc] using (show heapU8ErrorCode 6 = 8 from rfl))
      (pure_nestedChild_header_literal s0 first tail hl p out slice hb hpc hrun hsp hx0 hx1)
  · by_cases h81 : first.toNat = 129
    · have hf : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
      subst first
      cases tail with
      | nil =>
        have hc := nestedChild_header_model_code [129] e 1 he (by decide)
        exact pure_nestedChild_header_error_index s0 [129] p out slice e.code 2 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 2 = 1 from rfl))
          (pure_nestedChild_header_one_empty s0 p out slice hb hpc hrun hsp hx0 hx1)
      | cons second rest =>
        have hm := heapVecU8_81_model second rest
        by_cases hn : second.toNat < 128
        · have hc := nestedChild_header_model_code (129 :: second :: rest) e 2 he
            (by simpa only [hn, ↓reduceIte] using hm)
          exact pure_nestedChild_header_error_index s0 (129 :: second :: rest) p out slice e.code 3 (by decide)
            (by simpa only [hc] using (show heapU8ErrorCode 3 = 2 from rfl))
            (pure_nestedChild_header_one_noncanonical s0 second rest hn p out slice hb hpc hrun hsp hx0 hx1)
        · have hc := nestedChild_header_model_code (129 :: second :: rest) e 8 he
            (by simpa only [hn, ↓reduceIte] using hm)
          exact pure_nestedChild_header_error_index s0 (129 :: second :: rest) p out slice e.code 6 (by decide)
            (by simpa only [hc] using (show heapU8ErrorCode 6 = 8 from rfl))
            (pure_nestedChild_header_one_string s0 second rest (by omega) p out slice hb hpc hrun hsp hx0 hx1)
    · have hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183 := by omega
      have hm := heapVecU8_shortString_model first tail hp h81
      by_cases ht : first.toNat - 128 ≤ tail.length
      · have hc := nestedChild_header_model_code (first :: tail) e 8 he
          (by simpa only [ht, ↓reduceIte] using hm)
        exact pure_nestedChild_header_error_index s0 (first :: tail) p out slice e.code 6 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 6 = 8 from rfl))
          (pure_nestedChild_header_short_string_fit s0 first tail hp h81 ht p out slice hb hpc hrun hsp hx0 hx1)
      · have hc := nestedChild_header_model_code (first :: tail) e 1 he
          (by simpa only [ht, ↓reduceIte] using hm)
        exact pure_nestedChild_header_error_index s0 (first :: tail) p out slice e.code 2 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 2 = 1 from rfl))
          (pure_nestedChild_header_short_string_truncated s0 first tail hp h81 (by omega)
            p out slice hb hpc hrun hsp hx0 hx1)

end CaseStudies.AlloyRlp.Proofs
