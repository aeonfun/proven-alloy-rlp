module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LongAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- A nonempty canonical complete list is the only header class that can enter
the item loop. This predicate is a restriction on the partial theorem below,
not an additional hypothesis on the reviewed unrestricted export target. -/
def HeapVecU8HeaderOnly (bytes : List UInt8) : Prop :=
  ∀ header off, decodeHeader bytes = .ok (header, off) →
    header.list = true → header.payloadLength = 0

theorem heapVecU8_headerOnly_long (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hn : HeapVecU8HeaderOnly (first :: tail)) :
    first.toNat < 248 ∨
      tail.length < heapLongWidth first + bigEndian (tail.take (heapLongWidth first)) ∨
      (tail.take (heapLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (heapLongWidth first)) ≤ 55 := by
  by_cases hs : first.toNat < 248
  · exact Or.inl hs
  · right
    have hw := heapLongWidth_bounds first hp
    by_cases ht : tail.length < heapLongWidth first
    · left; omega
    · by_cases hz : (tail.take (heapLongWidth first)).head? = some 0
      · exact Or.inr (Or.inl hz)
      · by_cases hv : bigEndian (tail.take (heapLongWidth first)) ≤ 55
        · exact Or.inr (Or.inr hv)
        · by_cases hb : tail.length <
              heapLongWidth first + bigEndian (tail.take (heapLongWidth first))
          · exact Or.inl hb
          · have hlen : (tail.take (heapLongWidth first)).length = heapLongWidth first := by
              have hle : heapLongWidth first ≤ tail.length := by omega
              simpa only [List.length_take] using Nat.min_eq_left hle
            have hbound := bigEndian_fits (tail.take (heapLongWidth first)) (by omega)
            have hfull : 1 + heapLongWidth first +
                bigEndian (tail.take (heapLongWidth first)) ≤ (first :: tail).length := by
              simp only [List.length_cons]; omega
            have hwidth : first.toNat - (if 248 ≤ first.toNat then 247 else 183) =
                heapLongWidth first := rfl
            have hh : decodeHeader (first :: tail) =
                .ok (⟨true, bigEndian (tail.take (heapLongWidth first))⟩,
                  1 + heapLongWidth first) := by
              simp only [decodeHeader, show ¬first.toNat < 128 by omega,
                show ¬first.toNat ≤ 183 by omega,
                show ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) by omega,
                ↓reduceIte, hwidth, hlen, show ¬heapLongWidth first < heapLongWidth first by omega,
                hz, show ¬2^64 ≤ bigEndian (tail.take (heapLongWidth first)) by omega,
                hv, explicitHeader, hfull]
              simp only [show 248 ≤ first.toNat by omega, decide_true]
            have hzero := hn _ _ hh rfl
            simp only at hzero
            omega

theorem heapVecU8_headerOnly_placed [RlpHeapPlaced] (h : HeapContext)
    (bytes initial : List UInt8) (hn : HeapVecU8HeaderOnly bytes) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1
          (decodeVecU8Result bytes))) := by
  cases bytes with
  | nil => exact heapVecU8_empty h initial
  | cons first tail =>
    by_cases hlit : first.toNat < 128
    · exact heapVecU8_literal h first tail initial hlit
    · by_cases hs : first.toNat ≤ 183
      · by_cases h81 : first.toNat = 129
        · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
          subst first
          cases tail with
          | nil => exact heapVecU8_81_empty h initial
          | cons second rest => exact heapVecU8_81 h second rest initial
        · exact heapVecU8_shortString h first tail initial ⟨by omega, hs⟩ h81
      · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
        · by_cases hz : first.toNat = 192
          · have heq : first = 192 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq hz)
            subst first
            exact heapVecU8_emptyList h tail initial
          · by_cases ht : tail.length < first.toNat - 192
            · exact heapVecU8_shortList_truncated h first tail initial hl ht
            · have hh : decodeHeader (first :: tail) =
                  .ok (⟨true, first.toNat - 192⟩, 1) := by
                have hb : 1 + (first.toNat - 192) ≤ (first :: tail).length := by
                  simp only [List.length_cons]; omega
                simp only [decodeHeader, hlit, hs, hl, and_self, ↓reduceIte, explicitHeader, hb]
              have hzero := hn _ _ hh rfl
              simp only at hzero
              omega
        · have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
          exact heapVecU8_long_noalloc h first tail initial hp
            (heapVecU8_headerOnly_long first tail hp hn)

/-- Placement-generic partial result against the exact reviewed heap contract,
covering every input except a canonical complete nonempty list. -/
theorem heapVecU8_headerOnly (h : HeapContext) (bytes initial : List UInt8)
    (hn : HeapVecU8HeaderOnly bytes) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapCallSpec mpl h (decoderArgs bytes) bytes initial 1
        (decodeVecU8Result bytes)) := by
  refine ⟨by decide, 12, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapVecU8_headerOnly_placed h bytes initial hn
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u8" = heapPl12.base := by
    have hlook : lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (12, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl12, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC12.rebase heapPl12.base (fun _ => none)) heapPl12.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)))
  simpa only [Program.fnAddr_rebase, heapPC12_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
