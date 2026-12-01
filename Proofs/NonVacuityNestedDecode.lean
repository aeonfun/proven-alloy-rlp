module

public import CaseStudies.AlloyRlp.Proofs.NonVacuityWordEncodeMib
public import CaseStudies.AlloyRlp.Proofs.TierCNestedDecodeResources
public import CaseStudies.AlloyRlp.Proofs.TierCHeapModel
public import CaseStudies.AlloyRlp.Proofs.NonVacuityResources

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

theorem nested_decode_kib_layout (initial : List UInt8) (hi : initial.length = 1064) :
    ModelLayout alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement [] initial := by
  simp only [ModelLayout, modelRegions, callerRegions, List.map_append, List.map_cons,
    List.map_nil, DisproofRegion.toSpec, MemRegionSpec.roBytes, MemRegionSpec.rwBytes,
    List.length_map, List.length_nil, hi]
  simp only [startupRegions, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    DisproofRegion.toSpec, MemRegionSpec.roBytes, MemRegionSpec.rwBytes, MemRegionSpec.rwRegion,
    RegionsPairwiseDisjointB, List.all_cons,
    MemRegionSpec.disjointB]
  -- Every remaining check uses only bases and lengths. Erase the unused
  -- byte contents by definitional equality before the closed kernel decision.
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let x ← Lean.Elab.Tactic.getFVarId (Lean.mkIdent `initial)
    let target ← g.getType
    let nil := Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``UInt8)
    let closed := target.replaceFVar (Lean.mkFVar x) nil
    let next ← g.change closed
    Lean.Elab.Tactic.replaceMainGoal [next]
  decide +kernel

/-- Exact refined reserves for an empty initialized heap and model cover. -/
theorem nested_decode_kib_numbers :
    tierCFundingPhysicalReserve (modelContext 0) (tierCNestedDecodeFundingProfile 1024) = 676118784 ∧
    tierCFundingVirtualReserve (modelContext 0) (tierCNestedDecodeFundingProfile 1024) = 41938739200 := by
  decide +kernel

/-- The improved physical requirement is strictly weaker at 1 KiB. -/
theorem nested_decode_kib_strict :
    TierCNestedDecodeResourcesFit (modelContext 0) 1024 { physMemAvail := 805306368 : State } ∧
      ¬ TierCHeapResourcesFit (modelContext 0) 1024 { physMemAvail := 805306368 : State } := by
  constructor
  · refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro a ha
    change (Memory.empty.perm a).mapped = true at ha
    simp [Memory.empty, Memory.perm] at ha
  · intro hf
    have hp := hf.2.1
    change 1744015360 ≤ 805306368 at hp
    omega

/-- The unchanged generic gap expression retains its exact global input
ceiling even after physical backing is refined. This concerns the allocating
profile, not the separately proved resource-free header returns. -/
theorem nested_decode_allocating_profile_input_limit (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCNestedDecodeResourcesFit h n s) : n ≤ 356785 := by
  by_cases hn : n ≤ 356785
  · exact hn
  · have hu := ResourceWitnesses.tierC_resource_limit_upper h n (by omega)
    have hv := hf.2.2.2.2
    change tierCVirtualReserve h n ≤ 2^48 at hv
    omega

/-- No entry heap or amount of physical memory makes the retained allocating
profile satisfiable at a MiB. A sharper nested gap proof is still required. -/
theorem nested_decode_allocating_mib_impossible (h : HeapContext) (s : State) :
    ¬ TierCNestedDecodeResourcesFit h 1048576 s := by
  intro hf
  have hn := nested_decode_allocating_profile_input_limit h 1048576 s hf
  omega

/-- Every 1 KiB input has a complete call witness under the improved nested
physical accounting, including code, ABI, initialized heap and ownership. -/
theorem nested_decode_kib_witness (bytes : List UInt8) (hbytes : bytes.length = 1024) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 805306368 ∧
      s.mem ⊨ (Proofs.nestedHeapSpec allocatorTierCValidPlacement (modelContext γ)
        bytes (List.replicate 40 0) (decodeVecVecU8Result bytes)).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp }
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8"
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (List.replicate 40 0 ++ bytes)
    (nested_decode_kib_layout _ (by rw [List.length_append, List.length_replicate, hbytes])) pc (decoderArgs bytes call)
  let s := { modelState mem pc (decoderArgs bytes call) with physMemAvail := 805306368 }
  have ha : ArgsFit (decoderArgs bytes call) := by
    simp only [decoderArgs]
    rw [hbytes]
    decide +kernel
  have hborrow : tierCBorrowDomain call.input bytes.length 1 := by
    rw [hbytes]
    unfold tierCBorrowDomain
    decide +kernel
  have hfit : TierCNestedDecodeResourcesFit (modelContext γ) (tierCDecodeSize bytes) s := by
    have hcount : tierCDecodeSize bytes ≤ 1024 := by
      have hh := Proofs.tierC_decode_size_le bytes
      omega
    apply Proofs.tierCNestedDecodeResourcesFit_mono _ _ 1024 _ hcount
    refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
    · change tierCFundingPhysicalReserve (modelContext 0)
        (tierCNestedDecodeFundingProfile 1024) ≤ 805306368
      decide +kernel
    · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
      intro iv he
      subst iv
      decide +kernel
    · change tierCFundingVirtualReserve (modelContext 0)
        (tierCNestedDecodeFundingProfile 1024) ≤ 2^48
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
  · simp only [Proofs.nestedHeapSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (decoderArgs bytes call) ha, ⟨hborrow, by simp⟩,
      rfl, by decide +kernel, (by intro _; decide +kernel), Or.inr hfit⟩, ?_⟩
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState] using hm'

/-- A complete canonical KiB outer list, with no outside suffix, is admitted
in a state excluded by the previous resource predicate. Its children are empty,
but the nonempty outer vector really needs allocation. -/
theorem nested_decode_full_kib_strict_witness :
    let bytes : List UInt8 := [0xf9, 0x03, 0xfd] ++ List.replicate 1021 0xc0;
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    bytes.length = 1024 ∧ tierCDecodeSize bytes = 1024 ∧
      ∃ (γ : GhostName) (s : State),
        alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
        AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8") ∧
        s.physMemAvail = 805306368 ∧
        ¬ TierCHeapResourcesFit (modelContext γ) (tierCDecodeSize bytes) s ∧
        s.mem ⊨ (Proofs.nestedHeapSpec allocatorTierCValidPlacement (modelContext γ)
          bytes (List.replicate 40 0) (decodeVecVecU8Result bytes)).pre call s := by
  dsimp only
  let bytes : List UInt8 := [0xf9, 0x03, 0xfd] ++ List.replicate 1021 0xc0
  have hlen : bytes.length = 1024 := by simp [bytes]
  have hsize : tierCDecodeSize bytes = 1024 := by decide +kernel
  obtain ⟨γ, s, hpl, hcl, ha, hphys, hpre⟩ := nested_decode_kib_witness bytes hlen
  refine ⟨hlen, hsize, γ, s, hpl, hcl, ha, hphys, ?_, hpre⟩
  intro hf
  have hp := hf.2.1
  rw [hsize, hphys] at hp
  have he0 : tierCMappedReserve (modelContext 0) 1024 +
      tierCStepReserve (modelContext 0) 1024 = 1744015360 := by decide +kernel
  have he : tierCMappedReserve (modelContext γ) 1024 +
      tierCStepReserve (modelContext γ) 1024 = 1744015360 := he0
  rw [he] at hp
  omega


/-- Every allocation-free header return on a MiB borrowed slice has a complete
call witness with zero available physical memory. -/
theorem nested_decode_header_only_mib_witness (bytes : List UInt8) (hbytes : bytes.length = 1048576)
    (hnoalloc : TierCNestedDecodeHeaderOnly bytes) :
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
  have hfit : TierCNestedDecodeCallResourcesFit (modelContext γ) bytes s := Or.inl (Or.inl hnoalloc)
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



/-- Empty-list prefixes need no physical reserve regardless of the borrowed
suffix. The same state refutes the preceding consumed-item resource predicate. -/
theorem nested_decode_empty_prefix_mib_strict_witness (suffix : List UInt8)
    (hlen : suffix.length = 1048575) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_decode_vec_vec_u8") ∧
      s.physMemAvail = 0 ∧
      ¬ TierCNestedDecodeResourcesFit (modelContext γ) (tierCDecodeSize (0xc0 :: suffix)) s ∧
      s.mem ⊨ (Proofs.nestedHeapSpec allocatorTierCValidPlacement (modelContext γ)
        (0xc0 :: suffix) (List.replicate 40 0) (decodeVecVecU8Result (0xc0 :: suffix))).pre call s := by
  have hn : TierCNestedDecodeHeaderOnly (0xc0 :: suffix) := by
    intro header off hh hl
    have he : decodeHeader (0xc0 :: suffix) = .ok (⟨true, 0⟩, 1) := by
      simp [decodeHeader, explicitHeader]
    rw [he] at hh
    cases hh
    rfl
  obtain ⟨γ, s, hpl, hcl, ha, hphys, hpre⟩ := nested_decode_header_only_mib_witness
    (0xc0 :: suffix) (by simp [hlen]) hn
  refine ⟨γ, s, hpl, hcl, ha, hphys, ?_, hpre⟩
  intro hf
  have hp := hf.2.1
  rw [hphys] at hp
  change tierCFundingFootprint (modelContext γ) _ + _ + _ ≤ 0 at hp
  have hs : 0 < tierCFundingStepReserve (modelContext γ)
      (tierCNestedDecodeFundingProfile (tierCDecodeSize (0xc0 :: suffix))) := by
    unfold tierCFundingStepReserve MallocngStepBound MallocngBaseOverhead
    omega
  omega


end CaseStudies.AlloyRlp.NonVacuityMib
