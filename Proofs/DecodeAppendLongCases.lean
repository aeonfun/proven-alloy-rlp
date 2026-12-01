module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongNoAlloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Every long string or malformed/truncated long-list header executes a
proved complete wrapper path and satisfies all reviewed ownership, result and
accounting clauses. This partition assumes no successful payload decoding. -/
theorem append_long_noalloc_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (he : first.toNat < 248 ∨
      tail.length < appendLongWidth first + bigEndian (tail.take (appendLongWidth first)) ∨
      (tail.take (appendLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (appendLongWidth first)) ≤ 55)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    let prog := tchPC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (tierCAppendSpec tchMpl h (first :: tail) old data capacity oldConsumed oldError)) := by
  by_cases ht : tail.length < appendLongWidth first
  · exact append_long_truncated_placed h first tail hp ht old data capacity oldConsumed oldError
  · have hfield : appendLongWidth first ≤ tail.length := by omega
    have hw := appendLongWidth_bounds first hp
    cases tail with
    | nil => simp at hfield; omega
    | cons d0 rest =>
      by_cases hz : d0 = 0
      · subst d0
        exact append_long_zero_placed h first rest hp (by simpa using hfield) old data capacity oldConsumed oldError
      · by_cases hw1 : appendLongWidth first = 1
        · have hprefix : first.toNat = 184 ∨ first.toNat = 248 := by
            unfold appendLongWidth at hw1
            split at hw1 <;> omega
          have hd0 : 0 < d0.toNat := by
            have hn : d0.toNat ≠ 0 := by
              intro heq
              apply hz
              apply UInt8.eq_iff_toBitVec_eq.mpr
              exact BitVec.eq_of_toNat_eq heq
            omega
          by_cases hs : d0.toNat < 56
          · exact append_long_small_placed h first d0 rest hprefix ⟨hd0, hs⟩ old data capacity oldConsumed oldError
          · by_cases hf : rest.length < d0.toNat
            · exact append_long_one_placed h first d0 rest hprefix (by omega) (Or.inr hf) old data capacity oldConsumed oldError
            · have hstring : first.toNat < 248 := by
                simp only [hw1, List.take_succ_cons, List.take_zero, bigEndian,
                  List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
                  List.head?_cons, Option.some.injEq, hz, false_or,
                  List.length_cons] at he
                omega
              exact append_long_one_placed h first d0 rest hprefix (by omega) (Or.inl (by omega))
                old data capacity oldConsumed oldError
        · let field := (d0 :: rest).take (appendLongWidth first)
          let suffix := (d0 :: rest).drop (appendLongWidth first)
          have hlen : field.length = appendLongWidth first := by
            simp only [field, List.length_take, Nat.min_eq_left hfield]
          have hsplit : field ++ suffix = d0 :: rest := List.take_append_drop _ _
          have hlength : (d0 :: rest).length = appendLongWidth first + suffix.length := by
            have ht := congrArg List.length hsplit
            simpa only [List.length_append, hlen] using ht.symm
          have hwidth : 2 ≤ field.length ∧ field.length ≤ 8 := by omega
          have hprefix : first.toNat = 183 + field.length ∨
              first.toNat = 247 + field.length := by
            rw [hlen]
            unfold appendLongWidth
            split <;> omega
          have hhead : field.head? ≠ some 0 := by
            dsimp only [field]
            rw [List.take_cons (by omega)]
            simpa using hz
          have herr : first.toNat < 248 ∨ suffix.length < bigEndian field := by
            have hlarge := append_long_field_large field hwidth.1 hhead
            change first.toNat < 248 ∨
              (d0 :: rest).length < appendLongWidth first + bigEndian field ∨
              field.head? = some 0 ∨ bigEndian field ≤ 55 at he
            simp only [hhead, false_or] at he
            omega
          simpa only [hsplit] using append_long_field_placed h first field suffix hwidth hprefix hhead herr
            old data capacity oldConsumed oldError

end CaseStudies.AlloyRlp.Proofs
