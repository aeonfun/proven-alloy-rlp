module
public import CaseStudies.AlloyRlp.Proofs.NonVacuityMib
public import CaseStudies.AlloyRlp.Proofs.NonVacuityResources
public import CaseStudies.AlloyRlp.Proofs.TierCNestedEncodeResources

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

theorem nested_single_mib_profile (values : List UInt8) (hlen : values.length = 1048576) :
    tierCNestedEncodeFundingProfile [values] =
      ⟨⟨2097216, 2, 1114112, by decide⟩, true⟩ := by
  simp [tierCNestedEncodeFundingProfile, tierCNestedSize, tierCBlockCount, tierCBlockCost,
    hlen, VerifiedLibraries.Mallocng.MallocngMinBlockCost]

/-- Exact physical and virtual reserves for one MiB child in the witness heap. -/
theorem nested_single_mib_resource_numbers :
    tierCFundingPhysicalReserve (modelContext 0)
      ⟨⟨2097216, 2, 1114112, by decide⟩, true⟩ = 98738176 ∧
    tierCFundingVirtualReserve (modelContext 0)
      ⟨⟨2097216, 2, 1114112, by decide⟩, true⟩ = 3291582464 := by
  decide +kernel

/-- Up to one MiB of descriptors/payload and 128 nonempty children fit
256 MiB physical reserve and the 48-bit VA range, for every child distribution. -/
theorem nested_bounded_children_reserves (γ : GhostName) (values : List (List UInt8))
    (hbytes : tierCNestedSize values ≤ 1048576)
    (hchildren : tierCBlockCount (values.map List.length) ≤ 128) :
    tierCFundingPhysicalReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 268435456 ∧
    tierCFundingVirtualReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 2^48 := by
  have hcount : tierCFundingPeakCount (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 129 := by
    change max 0 (0 + (tierCBlockCount (values.map List.length) + 1)) ≤ 129
    omega
  have hphysical := Proofs.tierCNestedEncodeFunding_physical_bound (modelContext γ) values
  have hcost := Proofs.tierCNestedEncodeFunding_cost_bound (modelContext γ) values
  have hstep := Proofs.tierCNestedEncodeFunding_step_bound (modelContext γ) values
  change tierCFundingPeakCost (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤
    2 * tierCNestedSize values + 65536 * tierCBlockCount (values.map List.length) + max 0 (0 + 65536) at hcost
  have hcostCap : tierCFundingPeakCost (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 10551296 := by
    omega
  have hstepCap : tierCFundingStepReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 36192287 := by
    omega
  constructor
  · dsimp only at hphysical
    change tierCFundingPhysicalReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤
      6 * tierCNestedSize values + 91291710 + 65536 * tierCBlockCount (values.map List.length) +
      max 0 (0 + 65536) +
      24576 * ((88 + 8 * tierCFundingPeakCount (modelContext γ) (tierCNestedEncodeFundingProfile values)) / 101) +
      1056768 * tierCFundingPeakCount (modelContext γ) (tierCNestedEncodeFundingProfile values) at hphysical
    omega
  · have hm := Nat.mul_le_mul
      (show 1 + 80 + 2 * tierCFundingPeakCount (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 339 by omega)
      (show tierCFundingStepReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) + 4096 ≤
        36192287 + 4096 by omega)
    change 65536 + 100667392 +
      (33554432 + 48 * tierCFundingPeakCost (modelContext γ) (tierCNestedEncodeFundingProfile values) +
        tierCFundingStepReserve (modelContext γ) (tierCNestedEncodeFundingProfile values)) +
      (1 + 80 + 2 * tierCFundingPeakCount (modelContext γ) (tierCNestedEncodeFundingProfile values)) *
        (tierCFundingStepReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) + 4096) +
      tierCFundingStepReserve (modelContext γ) (tierCNestedEncodeFundingProfile values) ≤ 2^48
    omega

/-- Every borrowed one-MiB child, including descriptors, loaded code and the
initialized stock heap, has a complete encode/length precondition at 96 MiB. -/
theorem nested_single_mib_witness (values : List UInt8) (hlen : values.length = 1048576)
    (lengthOnly : Bool) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement
        (if lengthOnly then "rlp_length_vec_vec_u8" else "rlp_encode_vec_vec_u8")) ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (tierCEncodeNestedSpec allocatorTierCValidPlacement (modelContext γ)
        [values] [modelCall.output + 56#64]
        (if lengthOnly then [] else List.replicate 40 0) lengthOnly).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp }
  let child := modelCall.output + 56#64
  let record := tierCNestedInputRecord [values] [child]
  let args : CallMemory → List (Reg × BitVec 64) := fun m =>
    [(.x0, m.input), (.x1, 1#64)] ++ if lengthOnly then [] else [(.x2, m.output)]
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement
    (if lengthOnly then "rlp_length_vec_vec_u8" else "rlp_encode_vec_vec_u8")
  have hrecord : record.length = 16 := by
    simp [record, tierCNestedInputRecord, Proofs.wordLE_length]
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ []
    (List.replicate 40 0 ++ record ++ values)
    (raw_layout _ (by simp only [List.length_append, List.length_replicate, hrecord, hlen])) pc (args call)
  let s := { modelState mem pc (args call) with physMemAvail := 100663296 }
  have ha : ArgsFit (args call) := by cases lengthOnly <;> decide +kernel
  have hborrow : tierCNestedDomain call.input [values] [child] := by
    simp only [tierCNestedDomain, List.length_cons, List.length_nil, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq, hlen]
    dsimp only [call, child]
    unfold tierCBorrowDomain
    decide +kernel
  have hresources : TierCFundingResourcesFit (modelContext γ) (tierCNestedEncodeFundingProfile [values]) s := by
    rw [nested_single_mib_profile values hlen]
    refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
    · change tierCFundingPhysicalReserve (modelContext 0)
        ⟨⟨2097216, 2, 1114112, by decide⟩, true⟩ ≤ 100663296
      decide +kernel
    · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
      intro iv he
      subst iv
      decide +kernel
    · change tierCFundingVirtualReserve (modelContext 0)
        ⟨⟨2097216, 2, 1114112, by decide⟩, true⟩ ≤ 2^48
      decide +kernel
  have hsize : (encodeVecVecU8Result [values]).length < 2^63 := by
    rw [Proofs.encodeVecVecU8_length]
    have hb := Proofs.byteListPayloadLength_bounds values
    have hp := Proofs.nestedListPayloadLength_bound [values] (by
      intro bs hm
      simp only [List.mem_singleton] at hm
      subst bs
      omega)
    have hpay : Proofs.nestedListPayloadLength [values] < 2^64 := by
      simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, hlen] at hp
      omega
    have hh := Proofs.headerLength_bounds true (BitVec.ofNat 64 (Proofs.nestedListPayloadLength [values]))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpay] at hh
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, hlen] at hp
    omega
  have hm1 : mem ⊨ pointsToBytes call.input (record.map UInt8.toBitVec) ∗
      pointsToBytes child (values.map UInt8.toBitVec) ∗
      pointsToBytes call.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec) ∗
      memRegion (modelSp - 8192#64) 8192 ∗
      libraryData alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement ∗
      MallocngEnv mallocngIface γ (heapMallocngAddrs allocatorTierCValidPlacement)
        modelTp modelBrk mallocngZeroBudget [] s := by
    apply Satisfies.mono ?_ hm
    simp only [callerData, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj,
      List.map_append, pointsToBytes_append, List.length_map, List.length_append, List.length_replicate,
      hrecord]
    dsimp only [call, child, s, modelState, MallocngEnv]
    sep_entail
  have hm2 := Satisfies.pointsToBytes_to_ro hm1
  rw [sepConj_left_comm] at hm2
  have hm3 := Satisfies.pointsToBytes_to_ro hm2
  have hm4 : mem ⊨ tierCNestedInput call.input [values] [child] ∗
      pointsToBytes call.output ((List.replicate 40 (0 : UInt8)).map UInt8.toBitVec) ∗
      memRegion (modelSp - 8192#64) 8192 ∗
      libraryData alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement ∗
      MallocngEnv mallocngIface γ (heapMallocngAddrs allocatorTierCValidPlacement)
        modelTp modelBrk mallocngZeroBudget [] s := by
    apply Satisfies.mono ?_ hm3
    simp only [tierCNestedInput, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
      List.map_nil, sepAll]
    dsimp only [inputBytes, record]
    sep_entail
  refine ⟨γ, s, allocatorTierCValidPlacement_placeable, hcl, ?_, rfl, ?_⟩
  · exact ⟨rfl, rfl, by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel⟩
  · simp only [tierCEncodeNestedSpec, tierCHeapCallSpec, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (args call) ha, ⟨hborrow, hsize, by intro hi; rw [hi]; simp⟩,
      rfl, by decide +kernel, (by intro _; cases lengthOnly <;> decide +kernel), hresources⟩, ?_⟩
    cases lengthOnly
    · simpa only [Bool.false_eq_true, ↓reduceIte, libraryData, tierCHeapLibraryData,
        modelContext, heapScratchBytes, sepConj_assoc, s, call, modelState, child] using hm4
    · rw [sepConj_left_comm] at hm4
      have hm5 := Satisfies.of_sep_right hm4
      simpa only [↓reduceIte, sepConj_emp, libraryData, tierCHeapLibraryData,
        modelContext, heapScratchBytes, sepConj_assoc, s, call, modelState, child] using hm5

/-- The singleton-MiB resource family strictly exceeds the old precondition. -/
theorem nested_single_mib_resource_strict :
    let context : HeapContext :=
      { iface := mallocngIface, γ := 0, tp := 0x30000a4#64, brkStart := 0x6000000#64,
        budget := mallocngZeroBudget, dynamicIvs := [], staticIvs := [(0#64, 100667392)] };
    TierCFundingResourcesFit context (tierCNestedEncodeFundingProfile [List.replicate 1048576 0])
      { physMemAvail := 100663296 : State } ∧
    ¬ TierCHeapResourcesFit context 1048592 { physMemAvail := 100663296 : State } := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [CaseStudies.AlloyRlp.NonVacuityMib.nested_single_mib_profile
      (List.replicate 1048576 0) (List.length_replicate)]
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
    intro a ha
    change (Memory.empty.perm a).mapped = true at ha
    simp [Memory.empty, Memory.perm] at ha
  · intro ho
    have hh := CaseStudies.AlloyRlp.ResourceWitnesses.tierC_resource_limit_exact _ _ _ ho
    omega


end CaseStudies.AlloyRlp.NonVacuityMib
