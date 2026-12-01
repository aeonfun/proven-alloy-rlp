module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.NonVacuityResources
import CaseStudies.AlloyRlp.Proofs.NonVacuityMib
import CaseStudies.AlloyRlp.Proofs.NonVacuityWordEncodeMib
import CaseStudies.AlloyRlp.Proofs.NonVacuityNestedDecode
import CaseStudies.AlloyRlp.Proofs.NonVacuityNestedFirstChildMib
import CaseStudies.AlloyRlp.Proofs.NonVacuityRawNoAllocMib
import CaseStudies.AlloyRlp.Proofs.NonVacuityU64DecodeMib
import CaseStudies.AlloyRlp.Proofs.NonVacuityAppendMib
import CaseStudies.AlloyRlp.Proofs.NonVacuityNestedEncodeMib

/-! Concrete non-vacuity certificates. Local `let` bindings spell out the
witnesses without introducing new specification constants. The corresponding
construction proofs live in Proofs; each alias is checked against this full
statement by Lean and by the unchanged strict statement-closure audit. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

namespace NonVacuity

theorem tierC_resource_limit_attained :
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let minimal : HeapContext :=
      { iface := (context 0).iface, γ := (context 0).γ, tp := (context 0).tp,
        brkStart := (context 0).brkStart, budget := (context 0).budget,
        dynamicIvs := (context 0).dynamicIvs, staticIvs := [] };
    TierCHeapResourcesFit minimal 356785 { physMemAvail := 563901733888 }
    := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_attained

theorem tierC_resource_limit_upper :
    ∀ (h : HeapContext) (n : Nat), 356786 ≤ n → 2 ^ 48 < tierCVirtualReserve h n
    := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_upper

theorem tierC_resource_limit_exact :
    ∀ (h : HeapContext) (n : Nat) (s : Arm64.State), TierCHeapResourcesFit h n s → n ≤ 356785
    := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_exact

theorem tierC_resource_limit_numbers :
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let minimal : HeapContext :=
      { iface := (context 0).iface, γ := (context 0).γ, tp := (context 0).tp,
        brkStart := (context 0).brkStart, budget := (context 0).budget,
        dynamicIvs := (context 0).dynamicIvs, staticIvs := [] };
    tierCMappedReserve minimal 356785 + tierCStepReserve minimal 356785 = 563901733888 ∧
      tierCVirtualReserve minimal 356785 = 281474256641024 ∧
        tierCVirtualReserve minimal 356786 = 281477295843328
    := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_numbers

theorem tierC_resource_limit_with_static :
    ∀ (h : HeapContext) (n : Nat) (s : Arm64.State),
      0 < h.staticIvs.length → TierCHeapResourcesFit h n s → n ≤ 356783
    := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_with_static

theorem tierC_concrete_layout_limit_numbers :
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ := γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    (tierCMaxRequest 356783 ≤ MallocngMaxAllocSize ∧
        tierCMappedReserve (context 0) 356783 + tierCStepReserve (context 0) 356783 ≤ 2 ^ 40 ∧
          tierCVirtualReserve (context 0) 356783 ≤ 2 ^ 48) ∧
      tierCVirtualReserve (context 0) 356783 = 281472105243648 ∧
        tierCVirtualReserve (context 0) 356784 = 281475144433664
    := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_concrete_layout_limit_numbers

/-- A worst-case 1 MiB raw descriptor count fits 96 MiB, below 1 GiB. -/
theorem tierCRaw_resource_mib_count :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCRawResourcesFit context 1048576 { physMemAvail := 100663296 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCRaw_resource_mib_count

/-- This resource certificate covers every raw input up to 1 MiB, including
allocating lists, rather than only the empty-list example. -/
theorem tierCRaw_resource_mib (bytes : List UInt8) (hlen : bytes.length ≤ 1048576) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCRawResourcesFit context (decodeRawResult bytes).spans.length
      { physMemAvail := 100663296 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCRaw_resource_mib bytes hlen

/-- Strictly more callers satisfy the resources, witnessed at exactly 1 MiB. -/
theorem tierCRaw_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let bytes : List UInt8 := 0xc0 :: List.replicate 1048575 0;
    bytes.length = 1048576 ∧
      TierCRawResourcesFit context (decodeRawResult bytes).spans.length
        { physMemAvail := 100663296 } ∧
      ¬ TierCHeapResourcesFit context bytes.length { physMemAvail := 100663296 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCRaw_resource_strict

/-- Both reserves are linear; the physical coefficient is below 64. -/
theorem tierCRaw_resource_linear (count : Nat) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCRawPhysicalCharge context count + tierCRawStepReserve context count ≤
        48 * count + 39845888 ∧
      tierCRawVirtualReserve context count ≤ 2128 * count + 4294967296 :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCRaw_resource_linear count

/-- A 1 MiB word slice satisfies the new length-wrapper resources with 64 MiB. -/
theorem tierCWordLength_resource_mib :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    8 * 131072 = 1048576 ∧
      TierCRawResourcesFit context 131072 { physMemAvail := 67108864 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCWordLength_resource_mib

/-- On a zero-budget entry heap, length resources charge at most six physical
bytes per borrowed input byte, plus 38 MiB. VA is linear as well. -/
theorem tierCWordLength_resource_linear (words : Nat) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCRawPhysicalCharge context words + tierCRawStepReserve context words ≤
        6 * (8 * words) + 39845888 ∧
      tierCRawVirtualReserve context words ≤ 266 * (8 * words) + 4294967296 :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCWordLength_resource_linear words

/-- A nonempty word-list result needs the same resource reserve for every
outside suffix, with the complete borrowed input preserved by the export. -/
theorem tierC_word_suffix_resources (suffix : List UInt8) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCDecodeSize (0xc1 :: 0x01 :: suffix) = 2 ∧
      (decodeVecU64Result (0xc1 :: 0x01 :: suffix)).length = 1 ∧
      TierCHeapResourcesFit context (tierCDecodeSize (0xc1 :: 0x01 :: suffix))
        { physMemAvail := 268435456 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierC_word_suffix_resources suffix

/-- The nested decoder likewise allocates one child and one outer vector
under a reserve independent of the unused suffix. -/
theorem tierC_nested_suffix_resources (suffix : List UInt8) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCDecodeSize (0xc2 :: 0xc1 :: 0x01 :: suffix) = 3 ∧
      (decodeVecVecU8Result (0xc2 :: 0xc1 :: 0x01 :: suffix)).values.length = 1 ∧
      TierCHeapResourcesFit context (tierCDecodeSize (0xc2 :: 0xc1 :: 0x01 :: suffix))
        { physMemAvail := 268435456 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierC_nested_suffix_resources suffix

/-- A concrete 1 MiB borrowed input with an allocating first item is admitted
under 256 MiB physical memory, while the old precondition rejects it. -/
theorem tierC_prefix_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let bytes : List UInt8 := 0xc1 :: 0x01 :: List.replicate 1048574 0;
    bytes.length = 1048576 ∧
      TierCHeapResourcesFit context (tierCDecodeSize bytes) { physMemAvail := 268435456 } ∧
      ¬ TierCHeapResourcesFit context bytes.length { physMemAvail := 268435456 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierC_prefix_resource_strict

/-- A nonempty append result from zero initial capacity is funded under
256 MiB physical memory, independently of the unused borrowed suffix. -/
theorem tierC_append_suffix_resources (suffix : List UInt8) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCDecodeSize (0xc1 :: 0x01 :: suffix) = 2 ∧
      decodeAppendU64 [] (0xc1 :: 0x01 :: suffix) = ⟨[1], 2, 0⟩ ∧
      TierCHeapResourcesFit context (tierCDecodeSize (0xc1 :: 0x01 :: suffix) + 8 * 0)
        { physMemAvail := 268435456 } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierC_append_suffix_resources suffix

/-- The complete length-wrapper precondition is inhabited for a real 1 MiB
word slice with exactly 64 MiB available physical memory, loaded code and an
initialized stock heap. This includes ownership and ABI entry, beyond the
resource-only arithmetic certificates above. -/
theorem tierCWordLength_mib_precondition_nonvacuous :
    let values : List (BitVec 64) := List.replicate 131072 0#64;
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002000#64, output := 0#64, sp := 0x2000000#64 };
    8 * values.length = 1048576 ∧
      ∃ (γ : GhostName) (s : State),
        alloyRlpTierCHeapMultiLib.Placeable placement ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
        AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_length_vec_u64") ∧
        s.physMemAvail = 67108864 ∧
        s.mem ⊨ (tierCEncodeWordsSpec placement (context γ) values [] true).pre call s := by
  refine ⟨congrArg (fun n => 8 * n) (List.length_replicate (n := 131072) (a := 0#64)), ?_⟩
  exact CaseStudies.AlloyRlp.NonVacuityMib.word_length_witness (List.replicate 131072 0#64) (List.length_replicate)

/-- Previous word-encoder profile numbers, retained for compatibility. -/
theorem tierCWordEncode_mib_numbers :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCProfileMappedReserve context (tierCWordEncodeProfile 131072) +
      tierCProfileStepReserve context (tierCWordEncodeProfile 131072) = 155222016 ∧
    tierCProfileVirtualReserve context (tierCWordEncodeProfile 131072) = 3216736256 :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCWordEncode_mib_numbers

/-- A concrete new encoder resource state is excluded by its old resource precondition. -/
theorem tierCWordEncode_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCProfileResourcesFit context (tierCWordEncodeProfile 131072)
      { physMemAvail := 167772160 : State } ∧
    ¬ TierCHeapResourcesFit context 1048576 { physMemAvail := 167772160 : State } :=
  CaseStudies.AlloyRlp.ResourceWitnesses.tierCWordEncode_resource_strict

/-- The previous word-encoder profile has physical slope 52 per input byte. -/
theorem tierCWordEncode_physical_linear (h : HeapContext) (words : Nat) :
    tierCProfileMappedReserve h (tierCWordEncodeProfile words) +
      tierCProfileStepReserve h (tierCWordEncodeProfile words) ≤
    52 * (8 * words) + 100687902 +
      48 * max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) +
      8192 * tierCRawPeakCount h :=
  CaseStudies.AlloyRlp.Proofs.tierCWordEncode_physical_linear h words

/-- Every 1 MiB word slice has a simultaneous ABI, ownership, loaded-code,
initialized-heap and resource witness below 1 GiB available physical memory. -/
theorem tierCWordEncode_mib_precondition_nonvacuous (values : List (BitVec 64))
    (hwords : values.length = 131072) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_u64") ∧
      s.physMemAvail = 167772160 ∧
      s.mem ⊨ (tierCEncodeWordsSpec placement (context γ) values (List.replicate 40 0) false).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.word_encode_witness values hwords

/-- Every 1 MiB raw input has a complete admissible call state under 96 MiB
available physical memory, with its input, output, scratch, loaded code and
initialized heap present simultaneously. -/
theorem tierCRaw_mib_precondition_nonvacuous (bytes : List UInt8)
    (hbytes : bytes.length = 1048576) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let initial : List UInt8 := List.replicate 56 0;
    let call : CallMemory := { input := 0x3002038#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_header_decode_raw") ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 56 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCRawOutput (context γ) bytes.length m.output (decodeRawResult bytes) budget)
        (decodeRawResult bytes).error
        (fun h _ => TierCRawCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.raw_witness bytes hbytes
/-- Every 1 MiB word slice has a simultaneous ABI, ownership, loaded-code,
initialized-heap and resource witness below 1 GiB available physical memory. -/
theorem tierCWordEncode_mib_precondition_96mib (values : List (BitVec 64))
    (hwords : values.length = 131072) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_u64") ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (tierCEncodeWordsSpec placement (context γ) values (List.replicate 40 0) false).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.word_encode_witness_96mib values hwords


/-- The new word-encoder physical slope is five bytes per input byte. -/
theorem tierCWordEncodeFunding_physical_linear (h : HeapContext) (words : Nat) :
    tierCFundingPhysicalReserve h (tierCWordEncodeFundingProfile words) ≤
      5 * (8 * words) + 91291678 +
      max h.budget.peakCost (h.budget.liveCost + VerifiedLibraries.Mallocng.MallocngMinBlockCost) +
      24576 * ((88 + 8 * tierCRawPeakCount h) / 101) +
      1056768 * tierCRawPeakCount h :=
  Proofs.tierCWordEncodeFunding_physical_linear h words

/-- Fresh word decode has physical slope at most 64 per consumed byte. -/
theorem tierCU64DecodeFunding_physical_linear (h : HeapContext) (n : Nat) :
    tierCFundingPhysicalReserve h (tierCU64DecodeFundingProfile n) ≤
      64 * n + 91422846 + max h.budget.peakCost h.budget.liveCost +
      24576 * ((88 + 8 * max h.budget.peakCount (h.budget.liveCount + 2)) / 101) +
      1056768 * max h.budget.peakCount (h.budget.liveCount + 2) :=
  Proofs.tierCU64DecodeFunding_physical_linear h n

/-- Every 1 MiB word-decoder input has a complete admissible state at 160 MiB. -/
theorem tierCU64Decode_mib_precondition_nonvacuous (bytes : List UInt8)
    (hbytes : bytes.length = 1048576) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_u64") ∧
      s.physMemAvail = 167772160 ∧
      s.mem ⊨ (tierCFreshSpec placement (context γ) bytes (List.replicate 40 0)
        (decodeVecU64Result bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.u64_decode_witness bytes hbytes

/-- Exact reserves under the concrete code/data mapping envelope. -/
theorem tierCFunding_mib_numbers :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCFundingPhysicalReserve context (tierCU64DecodeFundingProfile 1048576) = 160669760 ∧
    tierCFundingVirtualReserve context (tierCU64DecodeFundingProfile 1048576) = 6132177920 ∧
    tierCFundingPhysicalReserve context (tierCWordEncodeFundingProfile 131072) = 97591296 := by
  decide +kernel

/-- Fresh word decode now admits states excluded by the preceding default profile. -/
theorem tierCU64DecodeFunding_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCFundingResourcesFit context (tierCU64DecodeFundingProfile 1048576)
      { physMemAvail := 167772160 : State } ∧
    ¬ TierCHeapResourcesFit context 1048576 { physMemAvail := 167772160 : State } := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro a ha
    change (Memory.empty.perm a).mapped = true at ha
    simp [Memory.empty, Memory.perm] at ha
  · intro ho
    have hh := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_exact _ _ _ ho
    omega

/-- Count-refined word encoding strictly expands the preceding fixed-count profile. -/
theorem tierCWordEncodeFunding_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCFundingResourcesFit context (tierCWordEncodeFundingProfile 131072)
      { physMemAvail := 100663296 : State } ∧
    ¬ TierCProfileResourcesFit context (tierCWordEncodeProfile 131072)
      { physMemAvail := 100663296 : State } := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro a ha
    change (Memory.empty.perm a).mapped = true at ha
    simp [Memory.empty, Memory.perm] at ha
  · intro ho
    have hb := ho.2.1
    change 155222016 ≤ 100663296 at hb
    omega

/-- Virtual-address reserve is linear for every fixed entry heap and static cover. -/
theorem tierCU64DecodeFunding_virtual_linear (h : HeapContext) (n : Nat) :
    let c := max h.budget.peakCount (h.budget.liveCount + 2)
    let k := h.staticIvs.length + 80 + 2 * c
    let base := 33566751 + 4096 * c
    tierCFundingVirtualReserve h (tierCU64DecodeFundingProfile n) ≤
      (1568 + 16 * k) * n + 65536 + (h.staticIvs.map Prod.snd).sum +
      33554432 + 48 * (131136 + max h.budget.peakCost h.budget.liveCost) +
      (k + 2) * base + k * 4096 :=
  Proofs.tierCU64DecodeFunding_virtual_linear h n

/-- Every MiB append input has a complete precondition witness at 160 MiB. -/
theorem tierCAppend_mib_precondition_nonvacuous (bytes : List UInt8)
    (hbytes : bytes.length = 1048576) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_append_u64") ∧
      s.physMemAvail = 167772160 ∧
      s.mem ⊨ (tierCAppendSpec placement (context γ) bytes [] 8#64 0 0#64 0#64).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.append_empty_witness bytes hbytes


/-- A MiB input with an empty-list prefix needs no available physical memory. -/
theorem tierCAppend_mib_noalloc_precondition_nonvacuous (suffix : List UInt8)
    (hlen : suffix.length = 1048575) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_append_u64") ∧
      s.physMemAvail = 0 ∧
      s.mem ⊨ (tierCAppendSpec placement (context γ) (0xc0 :: suffix) [] 8#64 0 0#64 0#64).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.append_empty_prefix_witness suffix hlen


/-- The complete no-growth append witness strictly exceeds the preceding contract. -/
theorem tierCAppend_mib_noalloc_precondition_strict (suffix : List UInt8)
    (hlen : suffix.length = 1048575) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_append_u64") ∧
      s.physMemAvail = 0 ∧
      ¬ TierCHeapResourcesFit (context γ) (tierCDecodeSize (0xc0 :: suffix)) s ∧
      s.mem ⊨ (tierCAppendSpec placement (context γ) (0xc0 :: suffix) [] 8#64 0 0#64 0#64).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.append_empty_prefix_strict_witness suffix hlen


/-- A borrowed one-MiB child has a complete nested call witness at 96 MiB. -/
theorem tierCNestedEncode_mib_precondition_nonvacuous (values : List UInt8)
    (hlen : values.length = 1048576) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_encode_vec_vec_u8") ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (tierCEncodeNestedSpec placement (context γ)
        [values] [0x3002038#64] (List.replicate 40 0) false).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_single_mib_witness values hlen false


/-- A borrowed one-MiB child has a complete nested call witness at 96 MiB. -/
theorem tierCNestedLength_mib_precondition_nonvacuous (values : List UInt8)
    (hlen : values.length = 1048576) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_length_vec_vec_u8") ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (tierCEncodeNestedSpec placement (context γ)
        [values] [0x3002038#64] [] true).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_single_mib_witness values hlen true


/-- The new nested profile admits a MiB child; the old precondition is
impossible for this same input for every state and entry heap. -/
theorem tierCNestedEncode_mib_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCFundingResourcesFit context (tierCNestedEncodeFundingProfile [List.replicate 1048576 0])
      { physMemAvail := 100663296 : State } ∧
    ¬ TierCHeapResourcesFit context 1048592 { physMemAvail := 100663296 : State } :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_single_mib_resource_strict

/-- Physical funding is linear in borrowed bytes plus actual nonempty children. -/
theorem tierCNestedEncodeFunding_physical_bound (h : HeapContext) (values : List (List UInt8)) :
    let c := tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values)
    tierCFundingPhysicalReserve h (tierCNestedEncodeFundingProfile values) ≤
      6 * tierCNestedSize values + 91291710 +
      65536 * tierCBlockCount (values.map List.length) +
      max h.budget.peakCost (h.budget.liveCost + 65536) +
      24576 * ((88 + 8 * c) / 101) + 1056768 * c :=
  Proofs.tierCNestedEncodeFunding_physical_bound h values


/-- All borrowed nested shapes up to one MiB with at most 128 nonempty
children fit 256 MiB physical reserve and the 48-bit VA range. -/
theorem tierCNestedEncode_bounded_children_resources (values : List (List UInt8))
    (hbytes : tierCNestedSize values ≤ 1048576)
    (hchildren : tierCBlockCount (values.map List.length) ≤ 128) :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCFundingPhysicalReserve context (tierCNestedEncodeFundingProfile values) ≤ 268435456 ∧
    tierCFundingVirtualReserve context (tierCNestedEncodeFundingProfile values) ≤ 2^48 :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_bounded_children_reserves 0 values hbytes hchildren


/-- Every 1 KiB nested-decoder input has a complete admissible state at 768 MiB. -/
theorem tierCNestedDecode_kib_precondition_nonvacuous (bytes : List UInt8)
    (hbytes : bytes.length = 1024) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 805306368 ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput (context γ) bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_kib_witness bytes hbytes

/-- Exact nested reserves after count refinement. -/
theorem tierCNestedDecode_kib_resource_numbers :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    tierCFundingPhysicalReserve context (tierCNestedDecodeFundingProfile 1024) = 676118784 ∧
    tierCFundingVirtualReserve context (tierCNestedDecodeFundingProfile 1024) = 41938739200 :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_kib_numbers

/-- Count refinement strictly expands the nested physical resource domain. -/
theorem tierCNestedDecode_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCNestedDecodeResourcesFit context 1024 { physMemAvail := 805306368 : State } ∧
      ¬ TierCHeapResourcesFit context 1024 { physMemAvail := 805306368 : State } :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_kib_strict

/-- Improved uniform backing, with the remaining large coefficient explicit. -/
theorem tierCNestedDecode_physical_bound (h : HeapContext) (n : Nat) :
    tierCFundingPhysicalReserve h (tierCNestedDecodeFundingProfile n) ≤
      562368 * n + 91841278 + max h.budget.peakCost h.budget.liveCost +
        1058816 * max h.budget.peakCount (h.budget.liveCount + 8) :=
  Proofs.tierCNestedDecode_physical_bound h n

/-- Minimum ghost costs still obstruct a uniform small physical coefficient. -/
theorem tierCNestedDecode_physical_accounting_limit (h : HeapContext) (n : Nat) :
    32768 * n ≤ tierCFundingPhysicalReserve h (tierCNestedDecodeFundingProfile n) :=
  Proofs.tierCNestedDecode_physical_lower h n

/-- The current gap envelope retains its quadratic obstruction. -/
theorem tierCNestedDecode_virtual_accounting_limit (h : HeapContext) (n : Nat) :
    64 * n * n ≤ tierCFundingVirtualReserve h (tierCNestedDecodeFundingProfile n) :=
  Proofs.tierCNestedDecode_virtual_lower h n


/-- A canonical KiB outer list with no unused suffix strictly expands the
previous complete call domain. -/
theorem tierCNestedDecode_full_kib_strict_precondition :
    let bytes : List UInt8 := [0xf9, 0x03, 0xfd] ++ List.replicate 1021 0xc0;
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    bytes.length = 1024 ∧ tierCDecodeSize bytes = 1024 ∧
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 805306368 ∧
      ¬ TierCHeapResourcesFit (context γ) (tierCDecodeSize bytes) s ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput (context γ) bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_full_kib_strict_witness


/-- The retained nested allocating profile has the old global VA ceiling,
independently of the entry heap and available physical memory. -/
theorem tierCNestedDecode_allocating_profile_input_limit (h : HeapContext) (n : Nat) (s : State) :
    TierCNestedDecodeResourcesFit h n s → n ≤ 356785 :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_allocating_profile_input_limit h n s

/-- The allocating profile still excludes a MiB in every entry state. This is
an accounting obstruction, not a counterexample to the implementation. -/
theorem tierCNestedDecode_allocating_mib_impossible (h : HeapContext) (s : State) :
    ¬ TierCNestedDecodeResourcesFit h 1048576 s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_allocating_mib_impossible h s

/-- Every MiB header-only nested input has a complete witness at zero physical availability. -/
theorem tierCNestedDecode_header_only_mib_precondition_nonvacuous (bytes : List UInt8)
    (hbytes : bytes.length = 1048576)
    (hnoalloc : TierCNestedDecodeHeaderOnly bytes) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput (context γ) bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_header_only_mib_witness bytes hbytes hnoalloc

/-- A complete MiB empty-list prefix call refutes the preceding nested reserve. -/
theorem tierCNestedDecode_empty_prefix_mib_precondition_strict (suffix : List UInt8)
    (hlen : suffix.length = 1048575) :
    let bytes : List UInt8 := 0xc0 :: suffix;
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      ¬ TierCNestedDecodeResourcesFit (context γ) (tierCDecodeSize bytes) s ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput (context γ) bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_empty_prefix_mib_strict_witness suffix hlen

/-- Every MiB immediate child-header error has a complete witness at zero physical availability. -/
theorem tierCNestedDecode_first_child_header_mib_precondition_nonvacuous (bytes : List UInt8)
    (hbytes : bytes.length = 1048576)
    (hnoalloc : TierCNestedDecodeFirstChildHeaderError bytes) :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput (context γ) bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_first_child_header_mib_witness bytes hbytes hnoalloc

/-- A complete MiB nonempty outer list with a first-child error refutes the preceding public precondition. -/
theorem tierCNestedDecode_first_child_mib_precondition_strict (suffix : List UInt8)
    (hlen : suffix.length = 1048571) :
    let bytes : List UInt8 := [0xfa, 0x0f, 0xff, 0xfc, 0x00] ++ suffix;
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let call : CallMemory := { input := 0x3002028#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      ¬ (TierCNestedDecodeHeaderOnly bytes ∨
        TierCNestedDecodeResourcesFit (context γ) (tierCDecodeSize bytes) s) ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 40 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ (List.replicate 40 (0 : UInt8)).length = 40)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCNestedOutput (context γ) bytes.length m.output (decodeVecVecU8Result bytes) budget)
        (decodeVecVecU8Result bytes).error
        (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.nested_decode_first_child_mib_strict_witness suffix hlen

/-- A complete MiB raw empty-list-prefix call refutes the preceding linear reserve. -/
theorem tierCRaw_empty_prefix_mib_precondition_strict (suffix : List UInt8)
    (hlen : suffix.length = 1048575) :
    let bytes : List UInt8 := 0xc0 :: suffix;
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun name => BitVec.ofNat 64
          (16777216 + List.idxOf name (alloyRlpTierCHeapMultiLib.data.map (·.sym)) * 65536) };
    let context : GhostName → HeapContext := fun γ =>
      { iface := mallocngIface, γ, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    let initial : List UInt8 := List.replicate 56 0;
    let call : CallMemory := { input := 0x3002038#64, output := 0x3002000#64, sp := 0x2000000#64 };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable placement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded placement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr placement "rlp_header_decode_raw") ∧
      s.physMemAvail = 0 ∧
      ¬ TierCRawResourcesFit (context γ) (decodeRawResult bytes).spans.length s ∧
      s.mem ⊨ (tierCHeapCallSpec placement (context γ) bytes.length 56 (decoderArgs bytes)
        (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
        (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
        (fun m budget => inputBytes m.input bytes ∗
          tierCRawOutput (context γ) bytes.length m.output (decodeRawResult bytes) budget)
        (decodeRawResult bytes).error
        (fun h _ => TierCRawCallResourcesFit h bytes)).pre call s :=
  CaseStudies.AlloyRlp.NonVacuityMib.raw_empty_prefix_mib_strict_witness suffix hlen

end NonVacuity

end CaseStudies.AlloyRlp
