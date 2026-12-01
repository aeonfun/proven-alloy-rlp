module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderErrorPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- All literal and short-string child headers, including every canonicality
and truncation failure, match the reviewed model with no wire-shape premise
beyond this internal prefix-class dispatch. -/
theorem pure_tierCVecU64_append_header_short_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (e : DecodeError)
    (he : decodeBytesList (first :: tail) = .error e) (hs : first.toNat ≤ 183)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (tierCU64HeaderErrorPost s0 (first :: tail) p out slice e.code) := by
  by_cases hl : first.toNat < 128
  · have hc := tierCU64_header_model_code (first :: tail) e 8 he
      (heapVecU64_literal_model first tail hl)
    exact pure_tierCU64_header_error_index s0 (first :: tail) p out slice e.code 6 (by decide)
      (by simpa only [hc] using (show heapU8ErrorCode 6 = 8 from rfl))
      (pure_tierCVecU64_append_header_literal s0 first tail slice p out hl hb hpc hrun hsp hx0 hx1)
  · by_cases h81 : first.toNat = 129
    · have hf : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
      subst first
      cases tail with
      | nil =>
        have hc := tierCU64_header_model_code [129] e 1 he (by decide)
        exact pure_tierCU64_header_error_index s0 [129] p out slice e.code 2 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 2 = 1 from rfl))
          (pure_tierCVecU64_append_header_81_empty s0 slice p out hpc hrun hsp hx0 hx1)
      | cons second rest =>
        have hm := heapVecU64_81_model second rest
        by_cases hn : second.toNat < 128
        · have hc := tierCU64_header_model_code (129 :: second :: rest) e 2 he
            (by simpa only [hn, ↓reduceIte] using hm)
          exact pure_tierCU64_header_error_index s0 (129 :: second :: rest) p out slice e.code 3 (by decide)
            (by simpa only [hc] using (show heapU8ErrorCode 3 = 2 from rfl))
            (by simpa only [hn, ↓reduceIte] using
              pure_tierCVecU64_append_header_81 s0 second rest slice p out hb hpc hrun hsp hx0 hx1)
        · have hc := tierCU64_header_model_code (129 :: second :: rest) e 8 he
            (by simpa only [hn, ↓reduceIte] using hm)
          exact pure_tierCU64_header_error_index s0 (129 :: second :: rest) p out slice e.code 6 (by decide)
            (by simpa only [hc] using (show heapU8ErrorCode 6 = 8 from rfl))
            (by simpa only [hn, ↓reduceIte] using
              pure_tierCVecU64_append_header_81 s0 second rest slice p out hb hpc hrun hsp hx0 hx1)
    · have hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183 := by omega
      have hm := heapVecU64_shortString_model first tail hp h81
      by_cases ht : first.toNat - 128 ≤ tail.length
      · have hc := tierCU64_header_model_code (first :: tail) e 8 he
          (by simpa only [ht, ↓reduceIte] using hm)
        exact pure_tierCU64_header_error_index s0 (first :: tail) p out slice e.code 6 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 6 = 8 from rfl))
          (by simpa only [show ¬tail.length < first.toNat - 128 by omega, ↓reduceIte] using
            pure_tierCVecU64_append_header_short_string s0 first tail slice p out hp h81 hb hpc hrun hsp hx0 hx1)
      · have hc := tierCU64_header_model_code (first :: tail) e 1 he
          (by simpa only [ht, ↓reduceIte] using hm)
        exact pure_tierCU64_header_error_index s0 (first :: tail) p out slice e.code 2 (by decide)
          (by simpa only [hc] using (show heapU8ErrorCode 2 = 1 from rfl))
          (by simpa only [show tail.length < first.toNat - 128 by omega, ↓reduceIte] using
            pure_tierCVecU64_append_header_short_string s0 first tail slice p out hp h81 hb hpc hrun hsp hx0 hx1)

end CaseStudies.AlloyRlp.Proofs
