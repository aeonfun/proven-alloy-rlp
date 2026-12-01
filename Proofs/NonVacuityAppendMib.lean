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

/-- Complete simultaneous code, ABI, initialized-heap and ownership witness
for every MiB append input, with either no growth or enough physical backing. -/
theorem append_empty_witness_at (bytes : List UInt8) (hbytes : bytes.length = 1048576)
    (physical : Nat)
    (hreserve : (decodeAppendU64 [] bytes).values.length ≤ 0 ∨
      tierCFundingPhysicalReserve (modelContext 0) (tierCU64DecodeFundingProfile 1048576) ≤ physical) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_append_u64") ∧
      s.physMemAvail = physical ∧
      s.mem ⊨ (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ)
        bytes [] 8#64 0 0#64 0#64).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp }
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_append_u64"
  have hrecord : (appendRecord 8 0 ⟨[], 0, 0⟩).length = 40 := by decide +kernel
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (appendRecord 8 0 ⟨[], 0, 0⟩ ++ bytes)
    (word_encode_layout _ (by rw [List.length_append, hrecord, hbytes])) pc (decoderArgs bytes call)
  let s := { modelState mem pc (decoderArgs bytes call) with physMemAvail := physical }
  have ha : ArgsFit (decoderArgs bytes call) := by
    simp only [decoderArgs]
    rw [hbytes]
    decide +kernel
  have hborrow : tierCBorrowDomain call.input bytes.length 1 := by
    rw [hbytes]
    unfold tierCBorrowDomain
    decide +kernel
  have hfit : (decodeAppendU64 [] bytes).values.length ≤ 0 ∨
      TierCFundingResourcesFit (modelContext γ)
        (tierCU64DecodeFundingProfile (tierCDecodeSize bytes)) s := by
    rcases hreserve with hfree | hreserve
    · exact Or.inl hfree
    · apply Or.inr
      have hcount : tierCDecodeSize bytes ≤ 1048576 := by
        have hh := Proofs.tierC_decode_size_le bytes
        omega
      apply Proofs.tierCU64DecodeFundingResourcesFit_mono _ _ 1048576 _ hcount
      refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
      · change tierCFundingPhysicalReserve (modelContext 0)
          (tierCU64DecodeFundingProfile 1048576) ≤ physical
        exact hreserve
      · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
        intro iv he
        subst iv
        decide +kernel
      · change tierCFundingVirtualReserve (modelContext 0)
          (tierCU64DecodeFundingProfile 1048576) ≤ 2^48
        decide +kernel
  have hm1 : mem ⊨ (call.input ↦ₛ bytes.map UInt8.toBitVec) ∗
      pointsToBytes call.output ((appendRecord 8 0 ⟨[], 0, 0⟩).map UInt8.toBitVec) ∗
      memRegion (modelSp - 8192#64) 8192 ∗
      libraryData alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement ∗
      MallocngEnv mallocngIface γ (heapMallocngAddrs allocatorTierCValidPlacement)
        modelTp modelBrk mallocngZeroBudget [] s := by
    apply Satisfies.mono ?_ hm
    simp only [callerData, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj,
      List.map_append, pointsToBytes_append, List.length_map, hrecord]
    dsimp only [call, s, modelState, MallocngEnv]
    sep_entail
  have hm' := Satisfies.pointsToBytes_to_ro hm1
  refine ⟨γ, s, allocatorTierCValidPlacement_placeable, hcl, ?_, rfl, ?_⟩
  · exact ⟨rfl, rfl, by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel⟩
  · simp only [tierCAppendSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (decoderArgs bytes call) ha,
      ⟨hborrow, by change (0 : Nat) ≤ 0; decide +kernel,
        by change (0 : Nat) ≤ 0; decide +kernel⟩,
      rfl, by decide +kernel, (by intro _; decide +kernel), hfit⟩, ?_⟩
    have howned : tierCOwnedVec (modelContext γ) 8#64 8 8 0 0 [] = emp := by
      simp [tierCOwnedVec, tierCVecStorage]
    simp only [modelContext] at howned
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState, List.map_nil, List.length_nil, List.flatten_nil,
      BitVec.reduceToNat, howned, emp_sepConj] using hm'


/-- Every MiB input, including nonempty lists and errors after growth, has a
complete precondition witness at 160 MiB. No unused suffix is needed. -/
theorem append_empty_witness (bytes : List UInt8) (hbytes : bytes.length = 1048576) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_append_u64") ∧
      s.physMemAvail = 167772160 ∧
      s.mem ⊨ (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ)
        bytes [] 8#64 0 0#64 0#64).pre call s :=
  append_empty_witness_at bytes hbytes 167772160 (Or.inr (by decide +kernel))

/-- An empty-list prefix with a MiB borrowed slice needs no available physical
memory. Code, input, result, scratch and initialized heap are present together. -/
theorem append_empty_prefix_witness (suffix : List UInt8) (hlen : suffix.length = 1048575) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_append_u64") ∧
      s.physMemAvail = 0 ∧
      s.mem ⊨ (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ)
        (0xc0 :: suffix) [] 8#64 0 0#64 0#64).pre call s := by
  apply append_empty_witness_at (0xc0 :: suffix) (by simp [hlen]) 0
  apply Or.inl
  simp [decodeAppendU64, decodeBytesList, decodeBytes, decodeHeader, explicitHeader,
    appendUIntItems, Except.mapError, Except.bind, Bind.bind]

/-- A complete new append precondition can hold while the previous consumed-item
resource predicate fails, even at its smallest possible index. -/
theorem append_empty_prefix_strict_witness (suffix : List UInt8) (hlen : suffix.length = 1048575) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_append_u64") ∧
      s.physMemAvail = 0 ∧
      ¬ TierCHeapResourcesFit (modelContext γ) (tierCDecodeSize (0xc0 :: suffix)) s ∧
      s.mem ⊨ (tierCAppendSpec allocatorTierCValidPlacement (modelContext γ)
        (0xc0 :: suffix) [] 8#64 0 0#64 0#64).pre call s := by
  obtain ⟨γ, s, hpl, hcl, ha, hphys, hpre⟩ := append_empty_prefix_witness suffix hlen
  refine ⟨γ, s, hpl, hcl, ha, hphys, ?_, hpre⟩
  intro hfit
  have hp := hfit.2.1
  rw [hphys] at hp
  unfold tierCMappedReserve at hp
  have hbase : 0 < MallocngBaseOverhead := by decide +kernel
  omega

end CaseStudies.AlloyRlp.NonVacuityMib
