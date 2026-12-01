module

public import CaseStudies.AlloyRlp.Proofs.NonVacuityNestedDecode
public import CaseStudies.AlloyRlp.Proofs.NestedVecFirstChildHeaderErrorModel

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

/-- Complete simultaneous code, ABI, stock heap and ownership witness for
immediate child-header errors, with no available physical memory. -/
theorem nested_decode_first_child_header_mib_witness (bytes : List UInt8) (hbytes : bytes.length = 1048576)
    (hnoalloc : TierCNestedDecodeFirstChildHeaderError bytes) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      s.mem ⊨ (Proofs.nestedHeapSpec allocatorTierCValidPlacement (modelContext γ)
        bytes (List.replicate 40 0) (decodeVecVecU8Result bytes)).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp }
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8"
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (List.replicate 40 0 ++ bytes)
    (word_encode_layout _ (by rw [List.length_append, List.length_replicate, hbytes])) pc (decoderArgs bytes call)
  let s := { modelState mem pc (decoderArgs bytes call) with physMemAvail := 0 }
  have ha : ArgsFit (decoderArgs bytes call) := by
    simp only [decoderArgs]
    rw [hbytes]
    decide +kernel
  have hborrow : tierCBorrowDomain call.input bytes.length 1 := by
    rw [hbytes]
    unfold tierCBorrowDomain
    decide +kernel
  have hfit : TierCNestedDecodeCallResourcesFit (modelContext γ) bytes s := Or.inl (Or.inr hnoalloc)
  have hm1 : mem ⊨ (call.input ↦ₛ bytes.map UInt8.toBitVec) ∗
      pointsToBytes call.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec) ∗
      memRegion (modelSp - 8192#64) 8192 ∗
      libraryData alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement ∗
      MallocngEnv mallocngIface γ (heapMallocngAddrs allocatorTierCValidPlacement)
        modelTp modelBrk mallocngZeroBudget [] s := by
    apply Satisfies.mono ?_ hm
    simp only [callerData, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj,
      List.map_append, pointsToBytes_append, List.length_map, List.length_replicate]
    dsimp only [call, s, modelState, MallocngEnv]
    sep_entail
  have hm' := Satisfies.pointsToBytes_to_ro hm1
  refine ⟨γ, s, allocatorTierCValidPlacement_placeable, hcl, ?_, rfl, ?_⟩
  · exact ⟨rfl, rfl, by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel⟩
  · simp only [Proofs.nestedHeapSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (decoderArgs bytes call) ha, ⟨hborrow, by simp⟩,
      rfl, by decide +kernel, (by intro _; decide +kernel), hfit⟩, ?_⟩
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState] using hm'

/-- A complete MiB outer list starts with a string where a child list is
required. Every remaining byte is arbitrary and ignored by this error path. -/
theorem nested_decode_first_child_mib_shape (suffix : List UInt8)
    (hlen : suffix.length = 1048571) :
    let bytes : List UInt8 := [0xfa, 0x0f, 0xff, 0xfc, 0x00] ++ suffix
    bytes.length = 1048576 ∧ tierCDecodeSize bytes = 1048576 ∧
      TierCNestedDecodeFirstChildHeaderError bytes ∧
      decodeVecVecU8 bytes = .error .unexpectedString := by
  dsimp only
  let bytes : List UInt8 := [0xfa, 0x0f, 0xff, 0xfc, 0x00] ++ suffix
  have hh : decodeHeader bytes = .ok (⟨true, 1048572⟩, 4) := by
    simp [bytes, decodeHeader, bigEndian, explicitHeader, hlen]
  have hp : (bytes.drop 4).take 1048572 = 0x00 :: suffix := by
    simp only [bytes, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
    apply List.take_of_length_le
    simp only [List.length_cons, hlen]
    omega
  have he : decodeBytesList ((bytes.drop 4).take 1048572) = .error .unexpectedString := by
    rw [hp]
    simp [decodeBytesList, decodeBytes, decodeHeader, Except.mapError, Except.bind, Bind.bind]
  refine ⟨by simp [hlen], ?_, ?_, ?_⟩
  · change tierCDecodeSize bytes = 1048576
    simp only [tierCDecodeSize, hh, ↓reduceIte]
  · exact ⟨⟨true, 1048572⟩, 4, .unexpectedString, hh, rfl, by decide, he⟩
  · exact Proofs.nestedVec_first_header_error_model bytes _ _ _ hh rfl (by decide) he

/-- These calls are strictly outside the immediately preceding public resource
predicate: their outer lists are nonempty and allocating reserves cannot fit. -/
theorem nested_decode_first_child_mib_strict_witness (suffix : List UInt8)
    (hlen : suffix.length = 1048571) :
    let bytes : List UInt8 := [0xfa, 0x0f, 0xff, 0xfc, 0x00] ++ suffix
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      ¬ (TierCNestedDecodeHeaderOnly bytes ∨
        TierCNestedDecodeResourcesFit (modelContext γ) (tierCDecodeSize bytes) s) ∧
      s.mem ⊨ (Proofs.nestedHeapSpec allocatorTierCValidPlacement (modelContext γ)
        bytes (List.replicate 40 0) (decodeVecVecU8Result bytes)).pre call s := by
  dsimp only
  let bytes : List UInt8 := [0xfa, 0x0f, 0xff, 0xfc, 0x00] ++ suffix
  obtain ⟨hbytes, hsize, hfirst, hdecode⟩ := nested_decode_first_child_mib_shape suffix hlen
  obtain ⟨γ, s, hpl, hcl, ha, hphys, hpre⟩ :=
    nested_decode_first_child_header_mib_witness bytes hbytes hfirst
  refine ⟨γ, s, hpl, hcl, ha, hphys, ?_, hpre⟩
  rintro (hn | hf)
  · obtain ⟨header, off, e, hh, hl, hpos, he⟩ := hfirst
    have hz := hn header off hh hl
    omega
  · rw [hsize] at hf
    exact nested_decode_allocating_mib_impossible _ _ hf

end CaseStudies.AlloyRlp.NonVacuityMib
