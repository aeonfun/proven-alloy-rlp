module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongOneFail
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongFailAll
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderErrorPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- All long-form strings and malformed/truncated long-form lists follow
proved actual child instructions to the independently reviewed error code. -/
theorem pure_tierCVecU64_append_header_long_noalloc [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (he : first.toNat < 248 ∨
      tail.length < heapLongWidth first + bigEndian (tail.take (heapLongWidth first)) ∨
      (tail.take (heapLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (heapLongWidth first)) ≤ 55)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (tierCU64HeaderErrorPost s0 (first :: tail) p out slice (decodeVecU64Result (first :: tail)).error) := by
  by_cases ht : tail.length < heapLongWidth first
  · have hm := heapVecU64_long_truncated_model first tail hp ht
    exact pure_tierCU64_header_error_index s0 (first :: tail) p out slice _ 2 (by decide)
      (by rw [hm]; rfl)
      (pure_tierCVecU64_append_header_long_truncated s0 first tail hp ht p out slice hb hpc hrun hsp hx0 hx1)
  · have hfield : heapLongWidth first ≤ tail.length := by omega
    have hw := heapLongWidth_bounds first hp
    cases tail with
    | nil => simp at hfield; omega
    | cons d0 rest =>
      by_cases hz : d0 = 0
      · subst d0
        have hm := heapVecU64_long_zero_model first rest hp (by simpa only [heap64LongWidth, heapLongWidth, List.length_cons] using hfield)
        exact pure_tierCU64_header_error_index s0 (first :: 0 :: rest) p out slice _ 1 (by decide)
          (by rw [hm]; rfl)
          (pure_tierCVecU64_append_header_long_zero s0 first rest hp (by simpa using hfield)
            p out slice hb hpc hrun hsp hx0 hx1)
      · by_cases hw1 : heapLongWidth first = 1
        · have hprefix : first.toNat = 184 ∨ first.toNat = 248 := by
            unfold heapLongWidth at hw1
            split at hw1 <;> omega
          have hd0 : 0 < d0.toNat := by
            have hn : d0.toNat ≠ 0 := by
              intro heq
              apply hz
              apply UInt8.eq_iff_toBitVec_eq.mpr
              exact BitVec.eq_of_toNat_eq heq
            omega
          by_cases hs : d0.toNat < 56
          · have hm := heapVecU64_long_small_model first d0 rest hprefix ⟨hd0, hs⟩
            exact pure_tierCU64_header_error_index s0 (first :: d0 :: rest) p out slice _ 4 (by decide)
              (by rw [hm]; rfl)
              (pure_tierCVecU64_append_header_long_one_small s0 first d0 rest hprefix ⟨hd0, hs⟩
                p out slice hb hpc hrun hsp hx0 hx1)
          · by_cases hf : rest.length < d0.toNat
            · have hm := heapVecU64_long_one_truncated_model first d0 rest hprefix (by omega) hf
              exact pure_tierCU64_header_error_index s0 (first :: d0 :: rest) p out slice _ 2 (by decide)
                (by rw [hm]; rfl)
                (pure_tierCVecU64_append_header_long_one_truncated s0 first d0 rest hprefix (by omega) hf
                  p out slice hb hpc hrun hsp hx0 hx1)
            · have hstring : first.toNat < 248 := by
                simp only [hw1, List.take_succ_cons, List.take_zero, bigEndian,
                  List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
                  List.head?_cons, Option.some.injEq, hz, false_or,
                  List.length_cons] at he
                omega
              have hm := heapVecU64_long_one_string_model first d0 rest (by omega) (by omega) (by omega)
              exact pure_tierCU64_header_error_index s0 (first :: d0 :: rest) p out slice _ 6 (by decide)
                (by rw [hm]; rfl)
                (pure_tierCVecU64_append_header_long_one_string s0 first d0 rest (by omega) (by omega) (by omega)
                  p out slice hb hpc hrun hsp hx0 hx1)
        · let field := (d0 :: rest).take (heapLongWidth first)
          let suffix := (d0 :: rest).drop (heapLongWidth first)
          have hlen : field.length = heapLongWidth first := by
            simp only [field, List.length_take, Nat.min_eq_left hfield]
          have hsplit : field ++ suffix = d0 :: rest := List.take_append_drop _ _
          have hlength : (d0 :: rest).length = heapLongWidth first + suffix.length := by
            have ht := congrArg List.length hsplit
            simpa only [List.length_append, hlen] using ht.symm
          have hwidth : 2 ≤ field.length ∧ field.length ≤ 8 := by omega
          have hprefix : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length := by
            rw [hlen]
            unfold heapLongWidth
            split <;> omega
          have hhead : field.head? ≠ some 0 := by
            dsimp only [field]
            rw [List.take_cons (by omega)]
            simpa using hz
          have hlarge := heap_be_long_large field hwidth.1 hhead
          have herr : first.toNat < 248 ∨ suffix.length < bigEndian field := by
            change first.toNat < 248 ∨
              (d0 :: rest).length < heapLongWidth first + bigEndian field ∨
              field.head? = some 0 ∨ bigEndian field ≤ 55 at he
            simp only [hhead, false_or] at he
            omega
          have hm := heapVecU64_long_field_model first field suffix hwidth hprefix hhead hlarge herr
          have hr := pure_tierCVecU64_append_header_long_field_error s0 first field suffix hwidth hprefix hhead herr
            p out slice (by simpa only [hsplit] using hb) hpc hrun hsp hx0 hx1
          by_cases hf : bigEndian field ≤ suffix.length
          · simp only [hf, ↓reduceIte] at hm hr
            simpa only [hsplit] using pure_tierCU64_header_error_index s0 (first :: (field ++ suffix))
              p out slice (decodeVecU64Result (first :: (field ++ suffix))).error 6 (by decide) (by rw [hm]; rfl) hr
          · simp only [hf, ↓reduceIte] at hm hr
            simpa only [hsplit] using pure_tierCU64_header_error_index s0 (first :: (field ++ suffix))
              p out slice (decodeVecU64Result (first :: (field ++ suffix))).error 2 (by decide) (by rw [hm]; rfl) hr

end CaseStudies.AlloyRlp.Proofs
