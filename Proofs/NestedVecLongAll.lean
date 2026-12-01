module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLongFour
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongFive
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongSix
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongSeven
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEight

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

theorem nestedVec_long_field [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (field tail initial : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian field) :
    let prog := nestedPC13.rebase nestedPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_vec_u8")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (nestedHeapSpec nestedMpl h (first :: (field ++ tail)) initial
          (decodeVecVecU8Result (first :: (field ++ tail))))) := by
  cases field with
  | nil =>
    simp at hw
  | cons d0 f1 =>
    cases f1 with
    | nil =>
      simp at hw
    | cons d1 f2 =>
      cases f2 with
      | nil =>
        exact nestedVec_long_two h first d0 d1 tail initial
          (by simpa using hp) (by simpa using hz) he
      | cons d2 f3 =>
        cases f3 with
        | nil =>
          exact nestedVec_long_three h first d0 d1 d2 tail initial
            (by simpa using hp) (by simpa using hz) he
        | cons d3 f4 =>
          cases f4 with
          | nil =>
            exact nestedVec_long_four h first d0 d1 d2 d3 tail initial
              (by simpa using hp) (by simpa using hz) he
          | cons d4 f5 =>
            cases f5 with
            | nil =>
              exact nestedVec_long_five h first d0 d1 d2 d3 d4 tail initial
                (by simpa using hp) (by simpa using hz) he
            | cons d5 f6 =>
              cases f6 with
              | nil =>
                exact nestedVec_long_six h first d0 d1 d2 d3 d4 d5 tail initial
                  (by simpa using hp) (by simpa using hz) he
              | cons d6 f7 =>
                cases f7 with
                | nil =>
                  exact nestedVec_long_seven h first d0 d1 d2 d3 d4 d5 d6 tail initial
                    (by simpa using hp) (by simpa using hz) he
                | cons d7 f8 =>
                  cases f8 with
                  | nil =>
                    exact nestedVec_long_eight h first d0 d1 d2 d3 d4 d5 d6 d7 tail initial
                      (by simpa using hp) (by simpa using hz) he
                  | cons d8 f9 =>
                    simp only [List.length_cons] at hw; omega

/-- Every long-form string, and every malformed or truncated long-form list,
returns before the first allocation. No restriction on the length-field width,
input suffix, output initialization or allocator state is introduced. -/
theorem nestedVec_long_noalloc [RlpTierCHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (he : first.toNat < 248 ∨
      tail.length < nestedLongWidth first + bigEndian (tail.take (nestedLongWidth first)) ∨
      (tail.take (nestedLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (nestedLongWidth first)) ≤ 55) :
    let prog := nestedPC13.rebase nestedPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_vec_u8")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (nestedHeapSpec nestedMpl h (first :: tail) initial
          (decodeVecVecU8Result (first :: tail)))) := by
  by_cases ht : tail.length < nestedLongWidth first
  · exact nestedVec_long_truncated h first tail initial hp ht
  · have hfield : nestedLongWidth first ≤ tail.length := by omega
    have hw := nestedLongWidth_bounds first hp
    cases tail with
    | nil => simp at hfield; omega
    | cons d0 rest =>
      by_cases hz : d0 = 0
      · subst d0
        exact nestedVec_long_zero h first rest initial hp (by simpa using hfield)
      · by_cases hw1 : nestedLongWidth first = 1
        · have hprefix : first.toNat = 184 ∨ first.toNat = 248 := by
            unfold nestedLongWidth at hw1
            split at hw1 <;> omega
          have hd0 : 0 < d0.toNat := by
            have hn : d0.toNat ≠ 0 := by
              intro heq
              apply hz
              apply UInt8.eq_iff_toBitVec_eq.mpr
              exact BitVec.eq_of_toNat_eq heq
            omega
          by_cases hs : d0.toNat < 56
          · exact nestedVec_long_small h first d0 rest initial hprefix ⟨hd0, hs⟩
          · by_cases hf : rest.length < d0.toNat
            · exact nestedVec_long_one_truncated h first d0 rest initial hprefix (by omega) hf
            · have hstring : first.toNat < 248 := by
                simp only [hw1, List.take_succ_cons, List.take_zero, bigEndian,
                  List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
                  List.head?_cons, Option.some.injEq, hz, false_or,
                  List.length_cons] at he
                omega
              exact nestedVec_long_one_string h first d0 rest initial
                (by omega) (by omega) (by omega)
        · let field := (d0 :: rest).take (nestedLongWidth first)
          let suffix := (d0 :: rest).drop (nestedLongWidth first)
          have hlen : field.length = nestedLongWidth first := by
            simp only [field, List.length_take, Nat.min_eq_left hfield]
          have hsplit : field ++ suffix = d0 :: rest := List.take_append_drop _ _
          have hlength : (d0 :: rest).length = nestedLongWidth first + suffix.length := by
            have ht := congrArg List.length hsplit
            simpa only [List.length_append, hlen] using ht.symm
          have hwidth : 2 ≤ field.length ∧ field.length ≤ 8 := by omega
          have hprefix : first.toNat = 183 + field.length ∨
              first.toNat = 247 + field.length := by
            rw [hlen]
            unfold nestedLongWidth
            split <;> omega
          have hhead : field.head? ≠ some 0 := by
            dsimp only [field]
            rw [List.take_cons (by omega)]
            simpa using hz
          have herr : first.toNat < 248 ∨ suffix.length < bigEndian field := by
            have hlarge := nested_be_long_large field hwidth.1 hhead
            change first.toNat < 248 ∨
              (d0 :: rest).length < nestedLongWidth first + bigEndian field ∨
              field.head? = some 0 ∨ bigEndian field ≤ 55 at he
            simp only [hhead, false_or] at he
            omega
          simpa only [hsplit] using nestedVec_long_field h first field suffix initial
            hwidth hprefix hhead herr

end CaseStudies.AlloyRlp.Proofs
