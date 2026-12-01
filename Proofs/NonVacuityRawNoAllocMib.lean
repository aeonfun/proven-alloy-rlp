module

public import CaseStudies.AlloyRlp.Proofs.NonVacuityMib

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

/-- A complete raw empty-list prefix call with a MiB borrowed slice and zero
available physical allocation memory. -/
theorem raw_empty_prefix_mib_witness (bytes : List UInt8) (hbytes : bytes.length = 1048576)
    (hhead : bytes.head? = some 0xc0) :
    let call : CallMemory :=
      { input := modelCall.output + 56#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_header_decode_raw") ∧
      s.physMemAvail = 0 ∧
      s.mem ⊨ (Proofs.Raw.rawResourceSpec allocatorTierCValidPlacement (modelContext γ)
        bytes (List.replicate 56 0) (decodeRawResult bytes)
        (fun h _ => TierCRawCallResourcesFit h bytes)).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 56#64, output := modelCall.output, sp := modelSp }
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_header_decode_raw"
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (List.replicate 56 0 ++ bytes)
    (raw_layout _ (by rw [List.length_append, List.length_replicate, hbytes])) pc (decoderArgs bytes call)
  let s := { modelState mem pc (decoderArgs bytes call) with physMemAvail := 0 }
  have ha : ArgsFit (decoderArgs bytes call) := by
    simp only [decoderArgs]
    rw [hbytes]
    decide +kernel
  have hborrow : tierCBorrowDomain call.input bytes.length 1 := by
    rw [hbytes]
    unfold tierCBorrowDomain
    decide +kernel
  have hfit : TierCRawCallResourcesFit (modelContext γ) bytes s := Or.inl hhead
  have hm1 : mem ⊨ (call.input ↦ₛ bytes.map UInt8.toBitVec) ∗
      pointsToBytes call.output ((List.replicate 56 (0 : UInt8)).map UInt8.toBitVec) ∗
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
  · simp only [Proofs.Raw.rawResourceSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (decoderArgs bytes call) ha, ⟨hborrow, by simp⟩,
      rfl, by decide +kernel, (by intro _; decide +kernel), hfit⟩, ?_⟩
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState] using hm'


/-- The complete new precondition holds while the prior raw reserve fails. -/
theorem raw_empty_prefix_mib_strict_witness (suffix : List UInt8)
    (hlen : suffix.length = 1048575) :
    let call : CallMemory :=
      { input := modelCall.output + 56#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_header_decode_raw") ∧
      s.physMemAvail = 0 ∧
      ¬ TierCRawResourcesFit (modelContext γ) (decodeRawResult (0xc0 :: suffix)).spans.length s ∧
      s.mem ⊨ (Proofs.Raw.rawResourceSpec allocatorTierCValidPlacement (modelContext γ)
        (0xc0 :: suffix) (List.replicate 56 0) (decodeRawResult (0xc0 :: suffix))
        (fun h _ => TierCRawCallResourcesFit h (0xc0 :: suffix))).pre call s := by
  obtain ⟨γ, s, hpl, hcl, ha, hphys, hpre⟩ := raw_empty_prefix_mib_witness
    (0xc0 :: suffix) (by simp [hlen]) rfl
  refine ⟨γ, s, hpl, hcl, ha, hphys, ?_, hpre⟩
  intro hf
  have hp := hf.2.1
  rw [hphys] at hp
  unfold tierCRawPhysicalCharge at hp
  omega

end CaseStudies.AlloyRlp.NonVacuityMib
