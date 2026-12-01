module

import CaseStudies.AlloyRlp.Theorems
import CaseStudies.AlloyRlp.Proofs.NonVacuityModel

/-! Concrete growing-vector regression witnesses. Nine one-byte integers
cross the byte vector's initial capacity of eight and the word vector's
initial capacity of four. Both exercises use the public no-OOM targets and
the existing fully loaded, initialized machine model. -/

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open NonVacuity Proofs.PremiseChecks
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private def growingInput : List UInt8 := 0xc9 :: List.replicate 9 1

private theorem growing_layout : ModelLayout alloyRlpHeapMultiLib allocatorHeapValidPlacement
    growingInput (List.replicate 40 0) := by decide +kernel

private theorem noOom_witness {lib : MultiPlacedLib} {mpl : MultiPlacement}
    {name : String} {h : HeapContext} {args : CallMemory → List (Reg × BitVec 64)}
    {bytes initial : List UInt8} {width : Nat} {result : HeapResult} {m : CallMemory}
    (hw : CallWitness lib mpl name (heapCallSpec mpl h args bytes initial width result) m) :
    CallWitness lib mpl name (heapNoOomCallSpec mpl h args bytes initial width result) m := hw

example : decodeVecU8Result growingInput = ⟨List.replicate 9 1, 9, 10, 0⟩ := by
  decide +kernel

example : decodeVecU64Result growingInput = ⟨(List.replicate 9 (wordLE 1)).flatten, 9, 10, 0⟩ := by
  decide +kernel

example : ∃ γ : GhostName,
    CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_vec_u8"
      (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs growingInput)
        growingInput (List.replicate 40 0) 1 (decodeVecU8Result growingInput)) modelCall := by
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_decode_vec_u8" (decoderArgs growingInput)
    growingInput (List.replicate 40 0) 1 (decodeVecU8Result growingInput)
    growing_layout (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (noOom_witness hw).exercise
    ((decodeVecU8_correct_unconditional : DecodeVecU8CorrectUnconditional) (modelContext γ) growingInput _)⟩

example : ∃ γ : GhostName,
    CallExercised alloyRlpHeapMultiLib allocatorHeapValidPlacement "rlp_decode_vec_u64"
      (heapNoOomCallSpec allocatorHeapValidPlacement (modelContext γ) (decoderArgs growingInput)
        growingInput (List.replicate 40 0) 8 (decodeVecU64Result growingInput)) modelCall := by
  obtain ⟨γ, hw⟩ := heapCallWitness "rlp_decode_vec_u64" (decoderArgs growingInput)
    growingInput (List.replicate 40 0) 8 (decodeVecU64Result growingInput)
    growing_layout (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨γ, (noOom_witness hw).exercise
    ((decodeVecU64_correct_unconditional : DecodeVecU64CorrectUnconditional) (modelContext γ) growingInput _)⟩

end CaseStudies.AlloyRlp.Testing
