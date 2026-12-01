module

public import CaseStudies.AlloyRlp.Spec.TierBTarget
public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.NonVacuityHeap

/-! Concrete non-vacuity certificates. Local `let` bindings spell out the
witnesses without introducing new specification constants. The corresponding
construction proofs live in Proofs; each alias is checked against this full
statement by Lean and by the unchanged strict statement-closure audit. The twelve
Tier B and sixteen Tier C heap certificates exercise the named guarded and
unconditional Props in Spec/TierBTarget and Spec/TierCHeapTarget. The input,
placement and heap witnesses are unchanged by this target cleanup. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

theorem decodeVecU8_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
      ∃ γ,
        (∃ s sf i off,
            lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
              alloyRlpHeapMultiLib.Placeable placement ∧
                alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
                  AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_vec_u8") ∧
                    s.mem ⊨
                        (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                              (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])).pre
                          call s ∧
                      Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                        SubroutineOutcome
                          (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                            (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01]))
                          call emp s sf) ∧
          decodeVecU8Result [0xc1, 0x01] = { payload := [1], length := 1, «consumed» := 2 }
    := CaseStudies.AlloyRlp.Witnesses.decodeVecU8_correct_nonvacuous

theorem tierCDecodeVecU64_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ,
        (∃ s sf i off,
            lookupBlockSym "rlp_decode_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
              alloyRlpTierCHeapMultiLib.Placeable placement ∧
                alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
                  AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_u64") ∧
                    s.mem ⊨
                        (tierCFreshSpec placement (context γ) [0xc1, 0x01] (List.replicate 40 0)
                              (decodeVecU64Result [0xc1, 0x01])).pre
                          call s ∧
                      Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                        SubroutineOutcome
                          (tierCFreshSpec placement (context γ) [0xc1, 0x01] (List.replicate 40 0)
                            (decodeVecU64Result [0xc1, 0x01]))
                          call emp s sf) ∧
          decodeVecU64Result [0xc1, 0x01] = { payload := wordLE 1, length := 1, «consumed» := 2 }
    := CaseStudies.AlloyRlp.Witnesses.tierCDecodeVecU64_correct_nonvacuous

theorem decodeBytes_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_decode_bytes" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpHeapMultiLib.Placeable placement ∧
            alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_bytes") ∧
                s.mem ⊨
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 170, 187]) [130, 170, 187]
                          (List.replicate 40 0) 1 (decodeBytesResult [130, 170, 187])).pre
                      call s ∧
                  Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 170, 187]) [130, 170, 187]
                        (List.replicate 40 0) 1 (decodeBytesResult [130, 170, 187]))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeBytes_correct_nonvacuous

theorem decodeString_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_decode_string" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpHeapMultiLib.Placeable placement ∧
            alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_string") ∧
                s.mem ⊨
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 104, 105]) [130, 104, 105]
                          (List.replicate 40 0) 1 (decodeStringResult [130, 104, 105])).pre
                      call s ∧
                  Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 104, 105]) [130, 104, 105]
                        (List.replicate 40 0) 1 (decodeStringResult [130, 104, 105]))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeString_correct_nonvacuous

theorem decodeVecU64_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_decode_vec_u64" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpHeapMultiLib.Placeable placement ∧
            alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_vec_u64") ∧
                s.mem ⊨
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                          (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01])).pre
                      call s ∧
                  Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                        (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01]))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeVecU64_correct_nonvacuous

theorem encodeBytesVec_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_encode_bytes_vec" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpHeapMultiLib.Placeable placement ∧
            alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_encode_bytes_vec") ∧
                s.mem ⊨
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [170, 187]) [170, 187]
                          (List.replicate 40 0) 1 (encodeBytesVecResult [170, 187])).pre
                      call s ∧
                  Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (heapNoOomCallSpec placement (context γ) (decoderArgs [170, 187]) [170, 187]
                        (List.replicate 40 0) 1 (encodeBytesVecResult [170, 187]))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeBytesVec_correct_nonvacuous

theorem encodeU64Vec_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_encode_u64_vec" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpHeapMultiLib.Placeable placement ∧
            alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_encode_u64_vec") ∧
                s.mem ⊨
                    (heapNoOomCallSpec placement (context γ)
                          (fun m => [(Reg.x0, 128#64), (Reg.x1, m.output)]) [] (List.replicate 40 0) 1
                          (encodeU64VecResult 128)).pre
                      call s ∧
                  Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (heapNoOomCallSpec placement (context γ)
                        (fun m => [(Reg.x0, 128#64), (Reg.x1, m.output)]) [] (List.replicate 40 0) 1
                        (encodeU64VecResult 128))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeU64Vec_correct_nonvacuous

theorem headerDecodeRaw_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_header_decode_raw") ∧
                s.mem ⊨
                    (tierCHeapCallSpec placement (context γ) 2 56 (decoderArgs [0xc1, 0x01])
                          (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 0).length = 56)
                          (fun m =>
                            inputBytes m.input [0xc1, 0x01] ∗
                              m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 56 0))
                          (fun m budget =>
                            inputBytes m.input [0xc1, 0x01] ∗
                              tierCRawOutput (context γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
                          (decodeRawResult [0xc1, 0x01]).error
                          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01])).pre
                      call s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (tierCHeapCallSpec placement (context γ) 2 56 (decoderArgs [0xc1, 0x01])
                        (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 0).length = 56)
                        (fun m =>
                          inputBytes m.input [0xc1, 0x01] ∗
                            m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 56 0))
                        (fun m budget =>
                          inputBytes m.input [0xc1, 0x01] ∗
                            tierCRawOutput (context γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
                        (decodeRawResult [0xc1, 0x01]).error
                          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01]))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecodeRaw_correct_nonvacuous

theorem decodeVecVecU8_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_decode_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
                s.mem ⊨
                    (tierCHeapCallSpec placement (context γ) 3 40 (decoderArgs [0xc2, 0xc1, 0x01])
                          (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 0).length = 40)
                          (fun m =>
                            inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                              m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 40 0))
                          (fun m budget =>
                            inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                              tierCNestedOutput (context γ) 3 m.output
                                (decodeVecVecU8Result [0xc2, 0xc1, 0x01]) budget)
                          (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
                        (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01])).pre
                      call s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (tierCHeapCallSpec placement (context γ) 3 40 (decoderArgs [0xc2, 0xc1, 0x01])
                        (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 0).length = 40)
                        (fun m =>
                          inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                            m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 40 0))
                        (fun m budget =>
                          inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                            tierCNestedOutput (context γ) 3 m.output
                              (decodeVecVecU8Result [0xc2, 0xc1, 0x01]) budget)
                        (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
                        (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01]))
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeVecVecU8_correct_nonvacuous

theorem encodeVecU64_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_encode_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_u64") ∧
                s.mem ⊨
                    (tierCEncodeWordsSpec placement (context γ) [1#64] (List.replicate 40 0) false).pre
                      call s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (tierCEncodeWordsSpec placement (context γ) [1#64] (List.replicate 40 0) false)
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeVecU64_correct_nonvacuous

theorem lengthVecU64_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_length_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_length_vec_u64") ∧
                s.mem ⊨ (tierCEncodeWordsSpec placement (context γ) [1#64] [] true).pre call s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome (tierCEncodeWordsSpec placement (context γ) [1#64] [] true) call
                      emp s sf
    := CaseStudies.AlloyRlp.Witnesses.lengthVecU64_correct_nonvacuous

theorem encodeVecVecU8_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_encode_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_vec_u8") ∧
                s.mem ⊨
                    (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64]
                          (List.replicate 40 0) false).pre
                      call s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64]
                        (List.replicate 40 0) false)
                      call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeVecVecU8_correct_nonvacuous

theorem lengthVecVecU8_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_length_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_length_vec_vec_u8") ∧
                s.mem ⊨
                    (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64] [] true).pre call
                      s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64] [] true) call emp
                      s sf
    := CaseStudies.AlloyRlp.Witnesses.lengthVecVecU8_correct_nonvacuous

theorem decodeAppendU64_correct_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    (∀ (mpl : MultiPlacement),
        alloyRlpTierCHeapMultiLib.Placeable mpl →
          AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) ∧
      ∃ γ s sf i off,
        lookupBlockSym "rlp_decode_append_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
          alloyRlpTierCHeapMultiLib.Placeable placement ∧
            alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
              AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_append_u64") ∧
                s.mem ⊨
                    (tierCAppendSpec placement (context γ) [0xc1, 0x01] [] (8#64) 0 0#64 0#64).pre call s ∧
                  Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                    SubroutineOutcome
                      (tierCAppendSpec placement (context γ) [0xc1, 0x01] [] (8#64) 0 0#64 0#64) call emp s
                      sf
    := CaseStudies.AlloyRlp.Witnesses.decodeAppendU64_correct_nonvacuous

theorem decodeVecU8_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpHeapMultiLib.Placeable placement ∧
          alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_vec_u8") ∧
              s.mem ⊨
                  (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                        (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01])).pre
                    call s ∧
                Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                      (List.replicate 40 0) 1 (decodeVecU8Result [0xc1, 0x01]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeVecU8_correct_unconditional_nonvacuous

theorem tierCDecodeVecU64_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_u64") ∧
              s.mem ⊨
                  (tierCFreshSpec placement (context γ) [0xc1, 0x01] (List.replicate 40 0)
                        (decodeVecU64Result [0xc1, 0x01])).pre
                    call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCFreshSpec placement (context γ) [0xc1, 0x01] (List.replicate 40 0)
                      (decodeVecU64Result [0xc1, 0x01]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.tierCDecodeVecU64_correct_unconditional_nonvacuous

theorem decodeBytes_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_bytes" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpHeapMultiLib.Placeable placement ∧
          alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_bytes") ∧
              s.mem ⊨
                  (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 170, 187]) [130, 170, 187]
                        (List.replicate 40 0) 1 (decodeBytesResult [130, 170, 187])).pre
                    call s ∧
                Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 170, 187]) [130, 170, 187]
                      (List.replicate 40 0) 1 (decodeBytesResult [130, 170, 187]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeBytes_correct_unconditional_nonvacuous

theorem decodeString_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_string" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpHeapMultiLib.Placeable placement ∧
          alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_string") ∧
              s.mem ⊨
                  (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 104, 105]) [130, 104, 105]
                        (List.replicate 40 0) 1 (decodeStringResult [130, 104, 105])).pre
                    call s ∧
                Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [130, 104, 105]) [130, 104, 105]
                      (List.replicate 40 0) 1 (decodeStringResult [130, 104, 105]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeString_correct_unconditional_nonvacuous

theorem decodeVecU64_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_vec_u64" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpHeapMultiLib.Placeable placement ∧
          alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_decode_vec_u64") ∧
              s.mem ⊨
                  (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                        (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01])).pre
                    call s ∧
                Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [0xc1, 0x01]) [0xc1, 0x01]
                      (List.replicate 40 0) 8 (decodeVecU64Result [0xc1, 0x01]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeVecU64_correct_unconditional_nonvacuous

theorem encodeBytesVec_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_encode_bytes_vec" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpHeapMultiLib.Placeable placement ∧
          alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_encode_bytes_vec") ∧
              s.mem ⊨
                  (heapNoOomCallSpec placement (context γ) (decoderArgs [170, 187]) [170, 187]
                        (List.replicate 40 0) 1 (encodeBytesVecResult [170, 187])).pre
                    call s ∧
                Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (heapNoOomCallSpec placement (context γ) (decoderArgs [170, 187]) [170, 187]
                      (List.replicate 40 0) 1 (encodeBytesVecResult [170, 187]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeBytesVec_correct_unconditional_nonvacuous

theorem encodeU64Vec_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_encode_u64_vec" alloyRlpHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpHeapMultiLib.Placeable placement ∧
          alloyRlpHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpHeapMultiLib.fnAddr placement "rlp_encode_u64_vec") ∧
              s.mem ⊨
                  (heapNoOomCallSpec placement (context γ) (fun m => [(Reg.x0, 128#64), (Reg.x1, m.output)])
                        [] (List.replicate 40 0) 1 (encodeU64VecResult 128)).pre
                    call s ∧
                Steps (alloyRlpHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (heapNoOomCallSpec placement (context γ)
                      (fun m => [(Reg.x0, 128#64), (Reg.x1, m.output)]) [] (List.replicate 40 0) 1
                      (encodeU64VecResult 128))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeU64Vec_correct_unconditional_nonvacuous

theorem headerDecodeRaw_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_header_decode_raw") ∧
              s.mem ⊨
                  (tierCHeapCallSpec placement (context γ) 2 56 (decoderArgs [0xc1, 0x01])
                        (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 0).length = 56)
                        (fun m =>
                          inputBytes m.input [0xc1, 0x01] ∗
                            m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 56 0))
                        (fun m budget =>
                          inputBytes m.input [0xc1, 0x01] ∗
                            tierCRawOutput (context γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
                        (decodeRawResult [0xc1, 0x01]).error
                          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01])).pre
                    call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCHeapCallSpec placement (context γ) 2 56 (decoderArgs [0xc1, 0x01])
                      (fun m => tierCBorrowDomain m.input 2 1 ∧ (List.replicate 56 0).length = 56)
                      (fun m =>
                        inputBytes m.input [0xc1, 0x01] ∗
                          m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 56 0))
                      (fun m budget =>
                        inputBytes m.input [0xc1, 0x01] ∗
                          tierCRawOutput (context γ) 2 m.output (decodeRawResult [0xc1, 0x01]) budget)
                      (decodeRawResult [0xc1, 0x01]).error
                          (fun h _ => TierCRawCallResourcesFit h [0xc1, 0x01]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecodeRaw_correct_unconditional_nonvacuous

theorem decodeVecVecU8_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
              s.mem ⊨
                  (tierCHeapCallSpec placement (context γ) 3 40 (decoderArgs [0xc2, 0xc1, 0x01])
                        (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 0).length = 40)
                        (fun m =>
                          inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                            m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 40 0))
                        (fun m budget =>
                          inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                            tierCNestedOutput (context γ) 3 m.output
                              (decodeVecVecU8Result [0xc2, 0xc1, 0x01]) budget)
                        (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
                        (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01])).pre
                    call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCHeapCallSpec placement (context γ) 3 40 (decoderArgs [0xc2, 0xc1, 0x01])
                      (fun m => tierCBorrowDomain m.input 3 1 ∧ (List.replicate 40 0).length = 40)
                      (fun m =>
                        inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                          m.output ↦ₛ List.map UInt8.toBitVec (List.replicate 40 0))
                      (fun m budget =>
                        inputBytes m.input [0xc2, 0xc1, 0x01] ∗
                          tierCNestedOutput (context γ) 3 m.output (decodeVecVecU8Result [0xc2, 0xc1, 0x01])
                            budget)
                      (decodeVecVecU8Result [0xc2, 0xc1, 0x01]).error
                        (fun h _ => TierCNestedDecodeCallResourcesFit h [0xc2, 0xc1, 0x01]))
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeVecVecU8_correct_unconditional_nonvacuous

theorem encodeVecU64_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_encode_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_u64") ∧
              s.mem ⊨
                  (tierCEncodeWordsSpec placement (context γ) [1#64] (List.replicate 40 0) false).pre
                    call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCEncodeWordsSpec placement (context γ) [1#64] (List.replicate 40 0) false) call
                    emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeVecU64_correct_unconditional_nonvacuous

theorem lengthVecU64_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_length_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_length_vec_u64") ∧
              s.mem ⊨ (tierCEncodeWordsSpec placement (context γ) [1#64] [] true).pre call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome (tierCEncodeWordsSpec placement (context γ) [1#64] [] true) call emp
                    s sf
    := CaseStudies.AlloyRlp.Witnesses.lengthVecU64_correct_unconditional_nonvacuous

theorem encodeVecVecU8_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_encode_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_vec_u8") ∧
              s.mem ⊨
                  (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64] (List.replicate 40 0)
                        false).pre
                    call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64]
                      (List.replicate 40 0) false)
                    call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.encodeVecVecU8_correct_unconditional_nonvacuous

theorem lengthVecVecU8_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_length_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_length_vec_vec_u8") ∧
              s.mem ⊨
                  (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64] [] true).pre call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCEncodeNestedSpec placement (context γ) [[]] [50343936#64] [] true) call emp s
                    sf
    := CaseStudies.AlloyRlp.Witnesses.lengthVecVecU8_correct_unconditional_nonvacuous

theorem decodeAppendU64_correct_unconditional_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ γ s sf i off,
      lookupBlockSym "rlp_decode_append_u64" alloyRlpTierCHeapMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
            AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_append_u64") ∧
              s.mem ⊨
                  (tierCAppendSpec placement (context γ) [0xc1, 0x01] [] (8#64) 0 0#64 0#64).pre call s ∧
                Steps (alloyRlpTierCHeapMultiLib.blockProgram placement i) s sf ∧
                  SubroutineOutcome
                    (tierCAppendSpec placement (context γ) [0xc1, 0x01] [] (8#64) 0 0#64 0#64) call emp s sf
    := CaseStudies.AlloyRlp.Witnesses.decodeAppendU64_correct_unconditional_nonvacuous

end CaseStudies.AlloyRlp
