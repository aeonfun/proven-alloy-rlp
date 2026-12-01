module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLongAll
public import CaseStudies.AlloyRlp.Proofs.NestedVecEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- A nonempty canonical complete list is the only header class that can enter
the item loop. This predicate is a restriction on the partial theorem below,
not an additional hypothesis on the reviewed unrestricted export target. -/
def NestedVecHeaderOnly (bytes : List UInt8) : Prop :=
  TierCNestedDecodeHeaderOnly bytes

theorem nestedVec_headerOnly_long (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hn : NestedVecHeaderOnly (first :: tail)) :
    first.toNat < 248 ∨
      tail.length < nestedLongWidth first + bigEndian (tail.take (nestedLongWidth first)) ∨
      (tail.take (nestedLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (nestedLongWidth first)) ≤ 55 := by
  by_cases hs : first.toNat < 248
  · exact Or.inl hs
  · right
    have hw := nestedLongWidth_bounds first hp
    by_cases ht : tail.length < nestedLongWidth first
    · left; omega
    · by_cases hz : (tail.take (nestedLongWidth first)).head? = some 0
      · exact Or.inr (Or.inl hz)
      · by_cases hv : bigEndian (tail.take (nestedLongWidth first)) ≤ 55
        · exact Or.inr (Or.inr hv)
        · by_cases hb : tail.length <
              nestedLongWidth first + bigEndian (tail.take (nestedLongWidth first))
          · exact Or.inl hb
          · have hlen : (tail.take (nestedLongWidth first)).length = nestedLongWidth first := by
              have hle : nestedLongWidth first ≤ tail.length := by omega
              simpa only [List.length_take] using Nat.min_eq_left hle
            have hbound := bigEndian_fits (tail.take (nestedLongWidth first)) (by omega)
            have hfull : 1 + nestedLongWidth first +
                bigEndian (tail.take (nestedLongWidth first)) ≤ (first :: tail).length := by
              simp only [List.length_cons]; omega
            have hwidth : first.toNat - (if 248 ≤ first.toNat then 247 else 183) =
                nestedLongWidth first := rfl
            have hh : decodeHeader (first :: tail) =
                .ok (⟨true, bigEndian (tail.take (nestedLongWidth first))⟩,
                  1 + nestedLongWidth first) := by
              simp only [decodeHeader, show ¬first.toNat < 128 by omega,
                show ¬first.toNat ≤ 183 by omega,
                show ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) by omega,
                ↓reduceIte, hwidth, hlen, show ¬nestedLongWidth first < nestedLongWidth first by omega,
                hz, show ¬2^64 ≤ bigEndian (tail.take (nestedLongWidth first)) by omega,
                hv, explicitHeader, hfull]
              simp only [show 248 ≤ first.toNat by omega, decide_true]
            have hzero := hn _ _ hh rfl
            simp only at hzero
            omega

theorem nestedVec_headerOnly_placed [RlpTierCHeapPlaced] (h : HeapContext)
    (bytes initial : List UInt8) (hn : NestedVecHeaderOnly bytes) :
    let prog := nestedPC13.rebase nestedPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_vec_u8")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (nestedHeapSpec nestedMpl h bytes initial
          (decodeVecVecU8Result bytes))) := by
  cases bytes with
  | nil => exact nestedVec_empty h initial
  | cons first tail =>
    by_cases hlit : first.toNat < 128
    · exact nestedVec_literal h first tail initial hlit
    · by_cases hs : first.toNat ≤ 183
      · by_cases h81 : first.toNat = 129
        · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
          subst first
          cases tail with
          | nil => exact nestedVec_81_empty h initial
          | cons second rest => exact nestedVec_81 h second rest initial
        · exact nestedVec_shortString h first tail initial ⟨by omega, hs⟩ h81
      · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
        · by_cases hz : first.toNat = 192
          · have heq : first = 192 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq hz)
            subst first
            exact nestedVec_emptyList h tail initial
          · by_cases ht : tail.length < first.toNat - 192
            · exact nestedVec_shortList_truncated h first tail initial hl ht
            · have hh : decodeHeader (first :: tail) =
                  .ok (⟨true, first.toNat - 192⟩, 1) := by
                have hb : 1 + (first.toNat - 192) ≤ (first :: tail).length := by
                  simp only [List.length_cons]; omega
                simp only [decodeHeader, hlit, hs, hl, and_self, ↓reduceIte, explicitHeader, hb]
              have hzero := hn _ _ hh rfl
              simp only at hzero
              omega
        · have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
          exact nestedVec_long_noalloc h first tail initial hp
            (nestedVec_headerOnly_long first tail hp hn)

/-- Placement-generic partial result against the exact reviewed heap contract,
covering every input except a canonical complete nonempty list. -/
theorem nestedVec_headerOnly (h : HeapContext) (bytes initial : List UInt8)
    (hn : NestedVecHeaderOnly bytes) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
      (fun mpl => nestedHeapSpec mpl h bytes initial
        (decodeVecVecU8Result bytes)) := by
  refine ⟨by decide, 13, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCHeapPlaced := ⟨mpl, hpl⟩
  have ht := nestedVec_headerOnly_placed h bytes initial hn
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_decode_vec_vec_u8" = nestedPl13.base := by
    have hlook : lookupBlockSym "rlp_decode_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (13, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, nestedPl13, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (nestedPC13.rebase nestedPl13.base (fun _ => none)) nestedPl13.base
    (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
      (nestedHeapSpec nestedMpl h bytes initial (decodeVecVecU8Result bytes)))
  simpa only [Program.fnAddr_rebase, nestedPC13_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
