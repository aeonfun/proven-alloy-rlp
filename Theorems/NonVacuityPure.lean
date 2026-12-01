module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.NonVacuityPure

/-! Concrete non-vacuity certificates. Local `let` bindings spell out the
witnesses without introducing new specification constants. The corresponding
construction proofs live in Proofs. The non-heap outcomes include all 13
process-preservation fields, using the concrete nonzero thread pointer
`0x30000a4`, break and physical budget of `modelState`. Each alias is checked against this full
statement by Lean and by the unchanged strict statement-closure audit. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

theorem decodeArray20_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_array20" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_array20") ∧
              s.mem ⊨
                  (arrayDecodeSpec (placement alloyRlpMultiLib) decodeArray20
                        (148 :: List.replicate 20 170) (List.replicate 48 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (arrayDecodeSpec (placement alloyRlpMultiLib) decodeArray20
                      (148 :: List.replicate 20 170) (List.replicate 48 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeArray20_correct_nonvacuous

theorem decodeArray32_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_array32" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_array32") ∧
              s.mem ⊨
                  (arrayDecodeSpec (placement alloyRlpMultiLib) decodeArray32
                        (160 :: List.replicate 32 170) (List.replicate 48 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (arrayDecodeSpec (placement alloyRlpMultiLib) decodeArray32
                      (160 :: List.replicate 32 170) (List.replicate 48 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeArray32_correct_nonvacuous

theorem array32Encode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_array32" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_encode_array32") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, m.input), (Reg.x1, m.output),
                            (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        (List.replicate 32 170) (List.replicate 40 0)
                        (encodeInto (encodeArray32 (List.replicate 32 170)) (List.replicate 40 0))
                        ((List.replicate 32 170).length = 32)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, m.input), (Reg.x1, m.output),
                          (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      (List.replicate 32 170) (List.replicate 40 0)
                      (encodeInto (encodeArray32 (List.replicate 32 170)) (List.replicate 40 0))
                      ((List.replicate 32 170).length = 32))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.array32Encode_correct_nonvacuous

theorem array32Length_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_array32" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_length_array32") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib) (fun m => [(Reg.x0, m.input)])
                        (List.replicate 32 170) [] (array32Length (List.replicate 32 170), [])
                        ((List.replicate 32 170).length = 32)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib) (fun m => [(Reg.x0, m.input)])
                      (List.replicate 32 170) [] (array32Length (List.replicate 32 170), [])
                      ((List.replicate 32 170).length = 32))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.array32Length_correct_nonvacuous

theorem decodeBool_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_bool" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_bool") ∧
              s.mem ⊨
                  (boolDecodeSpec (placement alloyRlpMultiLib) [1] (List.replicate 32 0)).pre call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (boolDecodeSpec (placement alloyRlpMultiLib) [1] (List.replicate 32 0)) call emp s
                    sf
    := CaseStudies.AlloyRlp.Witnesses.decodeBool_correct_nonvacuous

theorem boolEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_bool" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_encode_bool") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, 1#64), (Reg.x1, m.output),
                            (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [] (List.replicate 40 0)
                        (encodeInto (encodeBool (1#64 != 0)) (List.replicate 40 0))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, 1#64), (Reg.x1, m.output),
                          (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [] (List.replicate 40 0)
                      (encodeInto (encodeBool (1#64 != 0)) (List.replicate 40 0)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.boolEncode_correct_nonvacuous

theorem boolLength_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_bool" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_length_bool") ∧
              s.mem ⊨
                  (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 1#64)]
                        (boolLength (1#64 != 0))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 1#64)] (boolLength (1#64 != 0)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.boolLength_correct_nonvacuous

theorem bytesEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_bytes" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_encode_bytes") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [170, 187].length),
                            (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [170, 187] (List.replicate 40 0)
                        (encodeInto (encodeBytes [170, 187]) (List.replicate 40 0))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [170, 187].length),
                          (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [170, 187] (List.replicate 40 0)
                      (encodeInto (encodeBytes [170, 187]) (List.replicate 40 0)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.bytesEncode_correct_nonvacuous

theorem bytesLength_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_bytes" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_length_bytes") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m => [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [170, 187].length)])
                        [170, 187] [] (bytesLength [170, 187], [])).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m => [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [170, 187].length)])
                      [170, 187] [] (bytesLength [170, 187], []))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.bytesLength_correct_nonvacuous

theorem decodeExactArray32_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_exact_array32" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_exact_array32") ∧
              s.mem ⊨
                  (arrayDecodeSpec (placement alloyRlpMultiLib) decodeExactArray32
                        (160 :: List.replicate 32 170) (List.replicate 48 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (arrayDecodeSpec (placement alloyRlpMultiLib) decodeExactArray32
                      (160 :: List.replicate 32 170) (List.replicate 48 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeExactArray32_correct_nonvacuous

theorem decodeExactU64_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_exact_u64" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_exact_u64") ∧
              s.mem ⊨
                  (scalarDecodeSpec (placement alloyRlpMultiLib) decodeExactU64 [1]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (scalarDecodeSpec (placement alloyRlpMultiLib) decodeExactU64 [1]
                      (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeExactU64_correct_nonvacuous

theorem fixedEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_fixed_size_u64" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib)
                  "rlp_encode_fixed_size_u64") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib)
                        (fun m =>
                          [(Reg.x0, 128#64), (Reg.x1, m.output),
                            (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [] (List.replicate 40 0) fun x =>
                        encodeFixedSizeU64Into (128#64).toNat (List.replicate 40 0)).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib)
                      (fun m =>
                        [(Reg.x0, 128#64), (Reg.x1, m.output),
                          (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [] (List.replicate 40 0) fun x =>
                      encodeFixedSizeU64Into (128#64).toNat (List.replicate 40 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.fixedEncode_correct_nonvacuous

theorem headerEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_header_encode" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_header_encode") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, 1#64), (Reg.x1, 2#64), (Reg.x2, m.output),
                            (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [] (List.replicate 40 0)
                        (encodeInto (encodeHeader { list := 1#64 != 0, payloadLength := (2#64).toNat })
                          (List.replicate 40 0))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, 1#64), (Reg.x1, 2#64), (Reg.x2, m.output),
                          (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [] (List.replicate 40 0)
                      (encodeInto (encodeHeader { list := 1#64 != 0, payloadLength := (2#64).toNat })
                        (List.replicate 40 0)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerEncode_correct_nonvacuous

theorem headerLength_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_header_length" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_header_length") ∧
              s.mem ⊨
                  (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 1#64), (Reg.x1, 2#64)]
                        (headerLength { list := 1#64 != 0, payloadLength := (2#64).toNat })).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 1#64), (Reg.x1, 2#64)]
                      (headerLength { list := 1#64 != 0, payloadLength := (2#64).toNat }))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerLength_correct_nonvacuous

theorem iterEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_iter_u64" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib) "rlp_encode_iter_u64") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib)
                        (fun m =>
                          [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [1#64, 128#64].length),
                            (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        (u64Slice [1#64, 128#64]) (List.replicate 40 0)
                        (fun x =>
                          encodeIterU64Into (List.map BitVec.toNat [1#64, 128#64])
                            (List.replicate 40 0))
                        True 8).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib)
                      (fun m =>
                        [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [1#64, 128#64].length),
                          (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      (u64Slice [1#64, 128#64]) (List.replicate 40 0)
                      (fun x =>
                        encodeIterU64Into (List.map BitVec.toNat [1#64, 128#64]) (List.replicate 40 0))
                      True 8)
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.iterEncode_correct_nonvacuous

theorem encodeListU64_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_list_u64" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_encode_list_u64") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [1#64, 128#64].length),
                            (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        (u64Slice [1#64, 128#64]) (List.replicate 40 0)
                        (encodeInto (encodeListU64 (List.map BitVec.toNat [1#64, 128#64]))
                          (List.replicate 40 0))
                        True 8).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [1#64, 128#64].length),
                          (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      (u64Slice [1#64, 128#64]) (List.replicate 40 0)
                      (encodeInto (encodeListU64 (List.map BitVec.toNat [1#64, 128#64]))
                        (List.replicate 40 0))
                      True 8)
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeListU64_correct_nonvacuous

theorem listLengthU64_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_list_length_u64" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_list_length_u64") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m => [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [1#64, 128#64].length)])
                        (u64Slice [1#64, 128#64]) []
                        (listLengthU64 (List.map BitVec.toNat [1#64, 128#64]), []) True 8).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m => [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [1#64, 128#64].length)])
                      (u64Slice [1#64, 128#64]) []
                      (listLengthU64 (List.map BitVec.toNat [1#64, 128#64]), []) True 8)
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.listLengthU64_correct_nonvacuous

theorem decodeNonZeroU64_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_nonzero_u64" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib)
                  "rlp_decode_nonzero_u64") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib) (decoderArgs [1]) [1]
                        (List.replicate 32 0)
                        (fun x => ((nonZeroFields [1]).snd.snd.snd, fourWords (nonZeroFields [1])))
                        ((List.replicate 32 0).length = 32) 1 8).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib) (decoderArgs [1]) [1]
                      (List.replicate 32 0)
                      (fun x => ((nonZeroFields [1]).snd.snd.snd, fourWords (nonZeroFields [1])))
                      ((List.replicate 32 0).length = 32) 1 8)
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeNonZeroU64_correct_nonvacuous

theorem nonZeroEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_nonzero_u64" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib)
                  "rlp_encode_nonzero_u64") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib)
                        (fun m =>
                          [(Reg.x0, 128#64), (Reg.x1, m.output),
                            (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [] (List.replicate 40 0) fun x =>
                        encodeNonZeroU64Into (128#64).toNat (List.replicate 40 0)).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib)
                      (fun m =>
                        [(Reg.x0, 128#64), (Reg.x1, m.output),
                          (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [] (List.replicate 40 0) fun x =>
                      encodeNonZeroU64Into (128#64).toNat (List.replicate 40 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.nonZeroEncode_correct_nonvacuous

theorem nonZeroLength_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_nonzero_u64" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib)
                  "rlp_length_nonzero_u64") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib) (fun x => [(Reg.x0, 128#64)]) [] []
                        fun x => (nonZeroU64Length (128#64).toNat, [])).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib) (fun x => [(Reg.x0, 128#64)]) [] []
                      fun x => (nonZeroU64Length (128#64).toNat, []))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.nonZeroLength_correct_nonvacuous

theorem headerDecodeBytesString_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_header_decode_bytes_string" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib)
                  "rlp_header_decode_bytes_string") ∧
              s.mem ⊨
                  (sliceDecodeSpec (placement alloyRlpMultiLib) decodeBytesString [130, 170, 187]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (sliceDecodeSpec (placement alloyRlpMultiLib) decodeBytesString [130, 170, 187]
                      (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecodeBytesString_correct_nonvacuous

theorem headerDecodeBytesList_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_header_decode_bytes_list" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_header_decode_bytes_list") ∧
              s.mem ⊨
                  (sliceDecodeSpec (placement alloyRlpMultiLib) decodeBytesList [0xc1, 0x01]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (sliceDecodeSpec (placement alloyRlpMultiLib) decodeBytesList [0xc1, 0x01]
                      (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecodeBytesList_correct_nonvacuous

theorem rlpNew_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_new" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib) "rlp_new") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                        (List.replicate 16 0)
                        (fun m => rlpNewResult m.input.toNat [0xc1, 0x01] (List.replicate 16 0))
                        ((List.replicate 16 0).length = 16) 1 8).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                      (List.replicate 16 0)
                      (fun m => rlpNewResult m.input.toNat [0xc1, 0x01] (List.replicate 16 0))
                      ((List.replicate 16 0).length = 16) 1 8)
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.rlpNew_correct_nonvacuous

theorem headerDecodeStr_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_header_decode_str" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_header_decode_str") ∧
              s.mem ⊨
                  (sliceDecodeSpec (placement alloyRlpMultiLib) decodeStr [130, 104, 105]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (sliceDecodeSpec (placement alloyRlpMultiLib) decodeStr [130, 104, 105]
                      (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecodeStr_correct_nonvacuous

theorem strEncode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_str" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib) "rlp_encode_str") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib)
                        (fun m =>
                          [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [104, 105].length),
                            (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [104, 105] (List.replicate 40 0) fun x =>
                        encodeStrInto [104, 105] (List.replicate 40 0)).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib)
                      (fun m =>
                        [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [104, 105].length),
                          (Reg.x2, m.output), (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [104, 105] (List.replicate 40 0) fun x =>
                      encodeStrInto [104, 105] (List.replicate 40 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.strEncode_correct_nonvacuous

theorem strLength_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_str" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib) "rlp_length_str") ∧
              s.mem ⊨
                  (tierCCallSpec (placement alloyRlpTierCMultiLib)
                        (fun m => [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [104, 105].length)])
                        [104, 105] [] fun x => (strLength [104, 105], [])).pre
                    call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (tierCCallSpec (placement alloyRlpTierCMultiLib)
                      (fun m => [(Reg.x0, m.input), (Reg.x1, BitVec.ofNat 64 [104, 105].length)])
                      [104, 105] [] fun x => (strLength [104, 105], []))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.strLength_correct_nonvacuous

theorem decodeU128_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_u128" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_u128") ∧
              s.mem ⊨
                  (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU128 [1]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU128 [1] (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeU128_correct_nonvacuous

theorem u128Encode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_u128" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_encode_u128") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, 128#64), (Reg.x1, 0#64), (Reg.x2, m.output),
                            (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [] (List.replicate 40 0)
                        (encodeInto (encodeU128 (u128Value 128#64 0#64)) (List.replicate 40 0))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, 128#64), (Reg.x1, 0#64), (Reg.x2, m.output),
                          (Reg.x3, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [] (List.replicate 40 0)
                      (encodeInto (encodeU128 (u128Value 128#64 0#64)) (List.replicate 40 0)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.u128Encode_correct_nonvacuous

theorem u128Length_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_u128" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_length_u128") ∧
              s.mem ⊨
                  (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 128#64), (Reg.x1, 0#64)]
                        (u128Length (u128Value 128#64 0#64))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 128#64), (Reg.x1, 0#64)]
                      (u128Length (u128Value 128#64 0#64)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.u128Length_correct_nonvacuous

theorem decodeU16_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_u16" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_u16") ∧
              s.mem ⊨
                  (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU16 [1]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU16 [1] (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeU16_correct_nonvacuous

theorem decodeU32_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_u32" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_u32") ∧
              s.mem ⊨
                  (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU32 [1]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU32 [1] (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeU32_correct_nonvacuous

theorem decodeU64_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_u64" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_u64") ∧
              s.mem ⊨
                  (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU64 [1]
                        (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU64 [1] (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeU64_correct_nonvacuous

theorem u64Encode_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_encode_u64" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_encode_u64") ∧
              s.mem ⊨
                  (callSpec (placement alloyRlpMultiLib)
                        (fun m =>
                          [(Reg.x0, 128#64), (Reg.x1, m.output),
                            (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                        [] (List.replicate 40 0)
                        (encodeInto (encodeU64 (128#64).toNat) (List.replicate 40 0))).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (callSpec (placement alloyRlpMultiLib)
                      (fun m =>
                        [(Reg.x0, 128#64), (Reg.x1, m.output),
                          (Reg.x2, BitVec.ofNat 64 (List.replicate 40 0).length)])
                      [] (List.replicate 40 0)
                      (encodeInto (encodeU64 (128#64).toNat) (List.replicate 40 0)))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.u64Encode_correct_nonvacuous

theorem u64Length_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_length_u64" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_length_u64") ∧
              s.mem ⊨
                  (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 128#64)]
                        (u64Length (128#64).toNat)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (lengthSpec (placement alloyRlpMultiLib) [(Reg.x0, 128#64)]
                      (u64Length (128#64).toNat))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.u64Length_correct_nonvacuous

theorem decodeU8_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ s sf i off,
      lookupBlockSym "rlp_decode_u8" alloyRlpMultiLib.blocks = some (i, off) ∧
        alloyRlpMultiLib.Placeable (placement alloyRlpMultiLib) ∧
          alloyRlpMultiLib.CodeLoaded (placement alloyRlpMultiLib) s.mem ∧
            AapcsEntry s (alloyRlpMultiLib.fnAddr (placement alloyRlpMultiLib) "rlp_decode_u8") ∧
              s.mem ⊨
                  (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU8 [1] (List.replicate 32 0)).pre
                    call s ∧
                Steps (alloyRlpMultiLib.blockProgram (placement alloyRlpMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (scalarDecodeSpec (placement alloyRlpMultiLib) decodeU8 [1] (List.replicate 32 0))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeU8_correct_nonvacuous

end CaseStudies.AlloyRlp
