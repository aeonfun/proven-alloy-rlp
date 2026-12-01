module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesLongFields
public import CaseStudies.AlloyRlp.Proofs.HeapBytesEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Helper partition: only a canonical complete nonempty string needs malloc.
This is not an additional premise on the final unrestricted export target. -/
def HeapBytesHeaderOnly (bytes : List UInt8) : Prop :=
  ∀ header off, decodeHeader bytes = .ok (header, off) →
    header.list = false → header.payloadLength = 0

theorem heapBytes_headerOnly_long (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hn : HeapBytesHeaderOnly (first :: tail)) :
    248 ≤ first.toNat ∨
      tail.length < heapLongWidth first + bigEndian (tail.take (heapLongWidth first)) ∨
      (tail.take (heapLongWidth first)).head? = some 0 ∨
      bigEndian (tail.take (heapLongWidth first)) ≤ 55 := by
  by_cases hs : 248 ≤ first.toNat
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
                .ok (⟨false, bigEndian (tail.take (heapLongWidth first))⟩,
                  1 + heapLongWidth first) := by
              simp only [decodeHeader, show ¬first.toNat < 128 by omega,
                show ¬first.toNat ≤ 183 by omega,
                show ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) by omega,
                ↓reduceIte, hwidth, hlen, show ¬heapLongWidth first < heapLongWidth first by omega,
                hz, show ¬2^64 ≤ bigEndian (tail.take (heapLongWidth first)) by omega,
                hv, explicitHeader, hfull]
              simp only [show ¬248 ≤ first.toNat by omega, decide_false]
            have hzero := hn _ _ hh rfl
            simp only at hzero
            omega

theorem heapBytes_headerOnly_placed [RlpHeapPlaced] (h : HeapContext)
    (bytes initial : List UInt8) (hn : HeapBytesHeaderOnly bytes) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes))) := by
  cases bytes with
  | nil => exact heapBytes_empty h initial
  | cons first tail =>
    by_cases hlit : first.toNat < 128
    · have hh : decodeHeader (first :: tail) = .ok (⟨false, 1⟩, 0) := by simp [decodeHeader, hlit]
      have := hn _ _ hh rfl
      simp only at this
      omega
    · by_cases hs : first.toNat ≤ 183
      · by_cases h81 : first.toNat = 129
        · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
          subst first
          cases tail with
          | nil => exact heapBytes_shortTruncated h 129 [] initial (by decide) (by decide)
          | cons second rest =>
            by_cases hsmall : second.toNat < 128
            · exact heapBytes_noncanonicalSingle h second rest initial hsmall
            · have hh : decodeHeader (129 :: second :: rest) = .ok (⟨false, 1⟩, 1) := by
                simp [decodeHeader, hsmall, explicitHeader]
              have := hn _ _ hh rfl
              simp only at this
              omega
        · by_cases hz : first.toNat = 128
          · have heq : first = 128 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq hz)
            subst first
            exact heapBytes_emptyString h tail initial
          · by_cases ht : tail.length < first.toNat - 128
            · exact heapBytes_shortTruncated h first tail initial ⟨by omega, hs⟩ ht
            · have hh : decodeHeader (first :: tail) = .ok (⟨false, first.toNat - 128⟩, 1) := by
                have hb : 1 + (first.toNat - 128) ≤ (first :: tail).length := by
                  simp only [List.length_cons]; omega
                have hne : first.toNat - 128 ≠ 1 := by omega
                simp only [decodeHeader, hlit, hs, ↓reduceIte, hne, false_and, explicitHeader, hb]
              have hzero := hn _ _ hh rfl
              simp only at hzero
              omega
      · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
        · exact heapBytes_shortList h first tail initial hl
        · have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
          exact heapBytes_long_noalloc h first tail initial hp
            (heapBytes_headerOnly_long first tail hp hn)

/-- Placement-generic reviewed contract for every allocation-free header path,
including all malformed strings, all lists and the empty string. -/
theorem heapBytes_headerOnly (h : HeapContext) (bytes initial : List UInt8)
    (hn : HeapBytesHeaderOnly bytes) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => heapCallSpec mpl h (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)) := by
  refine ⟨by decide, 9, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapBytes_headerOnly_placed h bytes initial hn
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_bytes" = heapPl9.base := by
    have hlook : lookupBlockSym "rlp_decode_bytes" alloyRlpHeapMultiLib.blocks = some (9, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl9, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC9.rebase heapPl9.base (fun _ => none)) heapPl9.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC9_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
