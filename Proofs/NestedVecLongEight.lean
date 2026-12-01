module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedVec_long_eight [RlpTierCHeapPlaced] (h : HeapContext)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 191 ∨ first.toNat = 255) (hz : d0 ≠ 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) :
    let prog := nestedPC13.rebase nestedPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_vec_u8")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (nestedHeapSpec nestedMpl h (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)) initial
          (decodeVecVecU8Result (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [nestedVec_long_field_model first [d0, d1, d2, d3, d4, d5, d6, d7] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : first.toNat < 248 := by omega
    nested_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6, d7], tail, 8, 8
  · simp only [hf, ↓reduceIte]
    nested_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6, d7], tail, 8, 1

end CaseStudies.AlloyRlp.Proofs
