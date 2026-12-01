module

public import CaseStudies.AlloyRlp.Proofs.NonVacuityWordEncodeMib
public import CaseStudies.AlloyRlp.Proofs.TierCU64DecodeResources

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

/-- Every 1 MiB input, including full nonempty lists and errors after growth,
has a complete loaded-code, ABI, initialized-heap and owned-memory witness
with 160 MiB available physical memory. No unused suffix is needed. -/
theorem u64_decode_witness (bytes : List UInt8) (hbytes : bytes.length = 1048576) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_u64") ∧
      s.physMemAvail = 167772160 ∧
      s.mem ⊨ (tierCFreshSpec allocatorTierCValidPlacement (modelContext γ)
        bytes (List.replicate 40 0) (decodeVecU64Result bytes)).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp }
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_u64"
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (List.replicate 40 0 ++ bytes)
    (word_encode_layout _ (by rw [List.length_append, List.length_replicate, hbytes])) pc (decoderArgs bytes call)
  let s := { modelState mem pc (decoderArgs bytes call) with physMemAvail := 167772160 }
  have ha : ArgsFit (decoderArgs bytes call) := by
    simp only [decoderArgs]
    rw [hbytes]
    decide +kernel
  have hborrow : tierCBorrowDomain call.input bytes.length 1 := by
    rw [hbytes]
    unfold tierCBorrowDomain
    decide +kernel
  have hfit : TierCFundingResourcesFit (modelContext γ)
      (tierCU64DecodeFundingProfile (tierCDecodeSize bytes)) s := by
    have hcount : tierCDecodeSize bytes ≤ 1048576 := by
      have hh := Proofs.tierC_decode_size_le bytes
      omega
    apply Proofs.tierCU64DecodeFundingResourcesFit_mono _ _ 1048576 _ hcount
    refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
    · change tierCFundingPhysicalReserve (modelContext 0)
        (tierCU64DecodeFundingProfile 1048576) ≤ 167772160
      decide +kernel
    · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
      intro iv he
      subst iv
      decide +kernel
    · change tierCFundingVirtualReserve (modelContext 0)
        (tierCU64DecodeFundingProfile 1048576) ≤ 2^48
      decide +kernel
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
  · simp only [tierCFreshSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (decoderArgs bytes call) ha, ⟨hborrow, by simp⟩,
      rfl, by decide +kernel, (by intro _; decide +kernel), hfit⟩, ?_⟩
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState] using hm'


end CaseStudies.AlloyRlp.NonVacuityMib
