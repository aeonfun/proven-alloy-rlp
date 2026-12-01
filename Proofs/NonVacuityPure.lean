module

public import CaseStudies.AlloyRlp.Theorems.Array20
public import CaseStudies.AlloyRlp.Theorems.Array32
public import CaseStudies.AlloyRlp.Theorems.Array32Encode
public import CaseStudies.AlloyRlp.Theorems.Array32Length
public import CaseStudies.AlloyRlp.Theorems.Bool
public import CaseStudies.AlloyRlp.Theorems.BoolEncode
public import CaseStudies.AlloyRlp.Theorems.BoolLength
public import CaseStudies.AlloyRlp.Theorems.BytesEncode
public import CaseStudies.AlloyRlp.Theorems.BytesLength
public import CaseStudies.AlloyRlp.Theorems.ExactArray32
public import CaseStudies.AlloyRlp.Theorems.ExactU64
public import CaseStudies.AlloyRlp.Theorems.FixedEncode
public import CaseStudies.AlloyRlp.Theorems.HeaderEncode
public import CaseStudies.AlloyRlp.Theorems.HeaderLength
public import CaseStudies.AlloyRlp.Theorems.IterEncode
public import CaseStudies.AlloyRlp.Theorems.ListEncode
public import CaseStudies.AlloyRlp.Theorems.ListLength
public import CaseStudies.AlloyRlp.Theorems.NonZero
public import CaseStudies.AlloyRlp.Theorems.NonZeroEncode
public import CaseStudies.AlloyRlp.Theorems.NonZeroLength
public import CaseStudies.AlloyRlp.Theorems.Payload
public import CaseStudies.AlloyRlp.Theorems.RlpNew
public import CaseStudies.AlloyRlp.Theorems.Str
public import CaseStudies.AlloyRlp.Theorems.StrEncode
public import CaseStudies.AlloyRlp.Theorems.StrLength
public import CaseStudies.AlloyRlp.Theorems.U128
public import CaseStudies.AlloyRlp.Theorems.U128Encode
public import CaseStudies.AlloyRlp.Theorems.U128Length
public import CaseStudies.AlloyRlp.Theorems.U16
public import CaseStudies.AlloyRlp.Theorems.U32
public import CaseStudies.AlloyRlp.Theorems.U64
public import CaseStudies.AlloyRlp.Theorems.U64Encode
public import CaseStudies.AlloyRlp.Theorems.U64Length
public import CaseStudies.AlloyRlp.Theorems.U8
public import CaseStudies.AlloyRlp.Proofs.NonVacuityPureModel

/-! Actual placed-code calls for the caller-buffer exports. The witnesses use
nonempty successful inputs and output buffers large enough to observe results. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Witnesses
open Arm64 Arm64.Obj ProofLib
open NonVacuity
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private theorem pureTierA_placeable : alloyRlpMultiLib.Placeable (purePlacement alloyRlpMultiLib) :=
  MultiPlacedLib.placeable_of_checkPlaceable (by decide +kernel)
private theorem pureTierC_placeable : alloyRlpTierCMultiLib.Placeable (purePlacement alloyRlpTierCMultiLib) :=
  MultiPlacedLib.placeable_of_checkPlaceable (by decide +kernel)

theorem decodeArray20_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_array20"
      (arrayDecodeSpec (purePlacement alloyRlpMultiLib) decodeArray20 (0x94 :: List.replicate 20 0xaa) (List.replicate 48 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_array20"
      (arrayDecodeSpec (purePlacement alloyRlpMultiLib) decodeArray20 (0x94 :: List.replicate 20 0xaa) (List.replicate 48 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeArray20_correct (0x94 :: List.replicate 20 0xaa) (List.replicate 48 (0 : UInt8)))

theorem decodeArray32_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_array32"
      (arrayDecodeSpec (purePlacement alloyRlpMultiLib) decodeArray32 (0xa0 :: List.replicate 32 0xaa) (List.replicate 48 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_array32"
      (arrayDecodeSpec (purePlacement alloyRlpMultiLib) decodeArray32 (0xa0 :: List.replicate 32 0xaa) (List.replicate 48 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeArray32_correct (0xa0 :: List.replicate 32 0xaa) (List.replicate 48 (0 : UInt8)))

theorem array32Encode_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_array32"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      (List.replicate 32 (0xaa : UInt8)) (List.replicate 40 (0 : UInt8)) (encodeInto (encodeArray32 (List.replicate 32 (0xaa : UInt8))) (List.replicate 40 (0 : UInt8))) ((List.replicate 32 (0xaa : UInt8)).length = 32)) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_array32"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      (List.replicate 32 (0xaa : UInt8)) (List.replicate 40 (0 : UInt8)) (encodeInto (encodeArray32 (List.replicate 32 (0xaa : UInt8))) (List.replicate 40 (0 : UInt8))) ((List.replicate 32 (0xaa : UInt8)).length = 32)) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (array32Encode_correct (List.replicate 32 (0xaa : UInt8)) (List.replicate 40 (0 : UInt8)))

theorem array32Length_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_array32"
      (callSpec (purePlacement alloyRlpMultiLib) (fun m => [(.x0, m.input)])
      (List.replicate 32 (0xaa : UInt8)) [] (array32Length (List.replicate 32 (0xaa : UInt8)), []) ((List.replicate 32 (0xaa : UInt8)).length = 32)) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_array32"
      (callSpec (purePlacement alloyRlpMultiLib) (fun m => [(.x0, m.input)])
      (List.replicate 32 (0xaa : UInt8)) [] (array32Length (List.replicate 32 (0xaa : UInt8)), []) ((List.replicate 32 (0xaa : UInt8)).length = 32)) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (array32Length_correct (List.replicate 32 (0xaa : UInt8)))

theorem decodeBool_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_bool"
      (boolDecodeSpec (purePlacement alloyRlpMultiLib) ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_bool"
      (boolDecodeSpec (purePlacement alloyRlpMultiLib) ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeBool_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem boolEncode_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_bool"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (1#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeBool ((1#64) != 0)) (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_bool"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (1#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeBool ((1#64) != 0)) (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (boolEncode_correct (1#64) (List.replicate 40 (0 : UInt8)))

theorem boolLength_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_bool"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (1#64))] (boolLength ((1#64) != 0))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_bool"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (1#64))] (boolLength ((1#64) != 0))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (boolLength_correct (1#64))

theorem bytesEncode_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_bytes"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0xaa, 0xbb]).length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      ([0xaa, 0xbb]) (List.replicate 40 (0 : UInt8)) (encodeInto (encodeBytes ([0xaa, 0xbb])) (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_bytes"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0xaa, 0xbb]).length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      ([0xaa, 0xbb]) (List.replicate 40 (0 : UInt8)) (encodeInto (encodeBytes ([0xaa, 0xbb])) (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (bytesEncode_correct ([0xaa, 0xbb]) (List.replicate 40 (0 : UInt8)))

theorem bytesLength_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_bytes"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0xaa, 0xbb]).length)])
      ([0xaa, 0xbb]) [] (bytesLength ([0xaa, 0xbb]), [])) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_bytes"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0xaa, 0xbb]).length)])
      ([0xaa, 0xbb]) [] (bytesLength ([0xaa, 0xbb]), [])) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (bytesLength_correct ([0xaa, 0xbb]))

theorem decodeExactArray32_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_exact_array32"
      (arrayDecodeSpec (purePlacement alloyRlpMultiLib) decodeExactArray32 (0xa0 :: List.replicate 32 0xaa) (List.replicate 48 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_exact_array32"
      (arrayDecodeSpec (purePlacement alloyRlpMultiLib) decodeExactArray32 (0xa0 :: List.replicate 32 0xaa) (List.replicate 48 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeExactArray32_correct (0xa0 :: List.replicate 32 0xaa) (List.replicate 48 (0 : UInt8)))

theorem decodeExactU64_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_exact_u64"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeExactU64 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_exact_u64"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeExactU64 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeExactU64_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem fixedEncode_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_fixed_size_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
        (fun m => [(.x0, (128#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
        [] (List.replicate 40 (0 : UInt8)) (fun _ => encodeFixedSizeU64Into (128#64).toNat (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_fixed_size_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
        (fun m => [(.x0, (128#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
        [] (List.replicate 40 (0 : UInt8)) (fun _ => encodeFixedSizeU64Into (128#64).toNat (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (fixedEncode_correct (128#64) (List.replicate 40 (0 : UInt8)))

theorem headerEncode_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_encode"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (1#64)), (.x1, (2#64)), (.x2, m.output),
        (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeHeader ⟨(1#64) != 0, (2#64).toNat⟩) (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_encode"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (1#64)), (.x1, (2#64)), (.x2, m.output),
        (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeHeader ⟨(1#64) != 0, (2#64).toNat⟩) (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (headerEncode_correct (1#64) (2#64) (List.replicate 40 (0 : UInt8)))

theorem headerLength_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_length"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (1#64)), (.x1, (2#64))]
      (headerLength ⟨(1#64) != 0, (2#64).toNat⟩)) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_length"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (1#64)), (.x1, (2#64))]
      (headerLength ⟨(1#64) != 0, (2#64).toNat⟩)) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (headerLength_correct (1#64) (2#64))

theorem iterEncode_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_iter_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([1#64, 128#64]).length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
        (u64Slice ([1#64, 128#64])) (List.replicate 40 (0 : UInt8)) (fun _ => encodeIterU64Into (([1#64, 128#64]).map BitVec.toNat) (List.replicate 40 (0 : UInt8)))
        True 8) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_iter_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([1#64, 128#64]).length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
        (u64Slice ([1#64, 128#64])) (List.replicate 40 (0 : UInt8)) (fun _ => encodeIterU64Into (([1#64, 128#64]).map BitVec.toNat) (List.replicate 40 (0 : UInt8)))
        True 8) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (iterEncode_correct ([1#64, 128#64]) (List.replicate 40 (0 : UInt8)))

theorem encodeListU64_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_list_u64"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([1#64, 128#64]).length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      (u64Slice ([1#64, 128#64])) (List.replicate 40 (0 : UInt8)) (encodeInto (encodeListU64 (([1#64, 128#64]).map BitVec.toNat)) (List.replicate 40 (0 : UInt8)))
      True 8) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_list_u64"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([1#64, 128#64]).length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      (u64Slice ([1#64, 128#64])) (List.replicate 40 (0 : UInt8)) (encodeInto (encodeListU64 (([1#64, 128#64]).map BitVec.toNat)) (List.replicate 40 (0 : UInt8)))
      True 8) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (encodeListU64_correct ([1#64, 128#64]) (List.replicate 40 (0 : UInt8)))

theorem listLengthU64_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_list_length_u64"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([1#64, 128#64]).length)])
      (u64Slice ([1#64, 128#64])) [] (listLengthU64 (([1#64, 128#64]).map BitVec.toNat), []) True 8) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_list_length_u64"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([1#64, 128#64]).length)])
      (u64Slice ([1#64, 128#64])) [] (listLengthU64 (([1#64, 128#64]).map BitVec.toNat), []) True 8) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (listLengthU64_correct ([1#64, 128#64]))

theorem decodeNonZeroU64_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_decode_nonzero_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib) (decoderArgs ([1])) ([1]) (List.replicate 32 (0 : UInt8))
      (fun _ => ((nonZeroFields ([1])).2.2.2, fourWords (nonZeroFields ([1]))))
      ((List.replicate 32 (0 : UInt8)).length = 32) 1 8) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_decode_nonzero_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib) (decoderArgs ([1])) ([1]) (List.replicate 32 (0 : UInt8))
      (fun _ => ((nonZeroFields ([1])).2.2.2, fourWords (nonZeroFields ([1]))))
      ((List.replicate 32 (0 : UInt8)).length = 32) 1 8) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeNonZeroU64_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem nonZeroEncode_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_nonzero_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
        (fun m => [(.x0, (128#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
        [] (List.replicate 40 (0 : UInt8)) (fun _ => encodeNonZeroU64Into (128#64).toNat (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_nonzero_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
        (fun m => [(.x0, (128#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
        [] (List.replicate 40 (0 : UInt8)) (fun _ => encodeNonZeroU64Into (128#64).toNat (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (nonZeroEncode_correct (128#64) (List.replicate 40 (0 : UInt8)))

theorem nonZeroLength_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_length_nonzero_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib) (fun _ => [(.x0, (128#64))])
      [] [] (fun _ => (nonZeroU64Length (128#64).toNat, []))) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_length_nonzero_u64"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib) (fun _ => [(.x0, (128#64))])
      [] [] (fun _ => (nonZeroU64Length (128#64).toNat, []))) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (nonZeroLength_correct (128#64))

theorem headerDecodeBytesString_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_decode_bytes_string"
      (sliceDecodeSpec (purePlacement alloyRlpMultiLib) decodeBytesString ([0x82, 0xaa, 0xbb]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_decode_bytes_string"
      (sliceDecodeSpec (purePlacement alloyRlpMultiLib) decodeBytesString ([0x82, 0xaa, 0xbb]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (headerDecodeBytesString_correct ([0x82, 0xaa, 0xbb]) (List.replicate 32 (0 : UInt8)))

theorem headerDecodeBytesList_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_decode_bytes_list"
      (sliceDecodeSpec (purePlacement alloyRlpMultiLib) decodeBytesList ([0xc1, 0x01]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_decode_bytes_list"
      (sliceDecodeSpec (purePlacement alloyRlpMultiLib) decodeBytesList ([0xc1, 0x01]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (headerDecodeBytesList_correct ([0xc1, 0x01]) (List.replicate 32 (0 : UInt8)))

theorem rlpNew_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_new"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib) (decoderArgs ([0xc1, 0x01])) ([0xc1, 0x01]) (List.replicate 16 (0 : UInt8))
      (fun m => rlpNewResult m.input.toNat ([0xc1, 0x01]) (List.replicate 16 (0 : UInt8))) ((List.replicate 16 (0 : UInt8)).length = 16) 1 8) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_new"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib) (decoderArgs ([0xc1, 0x01])) ([0xc1, 0x01]) (List.replicate 16 (0 : UInt8))
      (fun m => rlpNewResult m.input.toNat ([0xc1, 0x01]) (List.replicate 16 (0 : UInt8))) ((List.replicate 16 (0 : UInt8)).length = 16) 1 8) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (rlpNew_correct ([0xc1, 0x01]) (List.replicate 16 (0 : UInt8)))

theorem headerDecodeStr_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_decode_str"
      (sliceDecodeSpec (purePlacement alloyRlpMultiLib) decodeStr ([0x82, 0x68, 0x69]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_header_decode_str"
      (sliceDecodeSpec (purePlacement alloyRlpMultiLib) decodeStr ([0x82, 0x68, 0x69]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (headerDecodeStr_correct ([0x82, 0x68, 0x69]) (List.replicate 32 (0 : UInt8)))

theorem strEncode_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_str"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0x68, 0x69]).length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      ([0x68, 0x69]) (List.replicate 40 (0 : UInt8)) (fun _ => encodeStrInto ([0x68, 0x69]) (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_encode_str"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0x68, 0x69]).length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      ([0x68, 0x69]) (List.replicate 40 (0 : UInt8)) (fun _ => encodeStrInto ([0x68, 0x69]) (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (strEncode_correct ([0x68, 0x69]) (List.replicate 40 (0 : UInt8)))

theorem strLength_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_length_str"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0x68, 0x69]).length)])
      ([0x68, 0x69]) [] (fun _ => (strLength ([0x68, 0x69]), []))) modelCall := by
  have hw : CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_length_str"
      (tierCCallSpec (purePlacement alloyRlpTierCMultiLib)
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 ([0x68, 0x69]).length)])
      ([0x68, 0x69]) [] (fun _ => (strLength ([0x68, 0x69]), []))) modelCall := by
    apply bufferCallWitness
    · exact pureTierC_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (strLength_correct ([0x68, 0x69]))

theorem decodeU128_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u128"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU128 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u128"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU128 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeU128_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem u128Encode_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_u128"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (128#64)), (.x1, (0#64)), (.x2, m.output),
        (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeU128 (u128Value (128#64) (0#64))) (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_u128"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (128#64)), (.x1, (0#64)), (.x2, m.output),
        (.x3, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeU128 (u128Value (128#64) (0#64))) (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (u128Encode_correct (128#64) (0#64) (List.replicate 40 (0 : UInt8)))

theorem u128Length_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_u128"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (128#64)), (.x1, (0#64))] (u128Length (u128Value (128#64) (0#64)))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_u128"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (128#64)), (.x1, (0#64))] (u128Length (u128Value (128#64) (0#64)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (u128Length_correct (128#64) (0#64))

theorem decodeU16_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u16"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU16 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u16"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU16 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeU16_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem decodeU32_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u32"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU32 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u32"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU32 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeU32_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem decodeU64_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u64"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU64 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u64"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU64 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeU64_correct ([1]) (List.replicate 32 (0 : UInt8)))

theorem u64Encode_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_u64"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (128#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeU64 (128#64).toNat) (List.replicate 40 (0 : UInt8)))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_encode_u64"
      (callSpec (purePlacement alloyRlpMultiLib)
      (fun m => [(.x0, (128#64)), (.x1, m.output), (.x2, BitVec.ofNat 64 (List.replicate 40 (0 : UInt8)).length)])
      [] (List.replicate 40 (0 : UInt8)) (encodeInto (encodeU64 (128#64).toNat) (List.replicate 40 (0 : UInt8)))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (u64Encode_correct (128#64) (List.replicate 40 (0 : UInt8)))

theorem u64Length_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_u64"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (128#64))] (u64Length (128#64).toNat)) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_length_u64"
      (lengthSpec (purePlacement alloyRlpMultiLib) [(.x0, (128#64))] (u64Length (128#64).toNat)) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (u64Length_correct (128#64))

theorem decodeU8_correct_nonvacuous :
    CallExercised alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u8"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU8 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
  have hw : CallWitness alloyRlpMultiLib (purePlacement alloyRlpMultiLib) "rlp_decode_u8"
      (scalarDecodeSpec (purePlacement alloyRlpMultiLib) decodeU8 ([1]) (List.replicate 32 (0 : UInt8))) modelCall := by
    apply bufferCallWitness
    · exact pureTierA_placeable
    · decide +kernel
    · decide +kernel
    · decide +kernel
  exact hw.exercise (decodeU8_correct ([1]) (List.replicate 32 (0 : UInt8)))

end CaseStudies.AlloyRlp.Witnesses
