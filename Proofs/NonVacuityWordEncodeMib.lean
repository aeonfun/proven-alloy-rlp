module
public import CaseStudies.AlloyRlp.Proofs.NonVacuityModel
public import CaseStudies.AlloyRlp.Proofs.ListModel
public import CaseStudies.AlloyRlp.Proofs.TierCWordEncodeResources

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

theorem word_encode_layout (initial : List UInt8) (hi : initial.length = 1048616) :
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

/-- Every 1 MiB aligned word slice has a complete encoder call witness with
160 MiB available physical memory, including code, input, result and stock heap. -/
theorem word_encode_witness_at (values : List (BitVec 64)) (hwords : values.length = 131072)
    (physical : Nat)
    (hphysical : tierCFundingPhysicalReserve (modelContext 0)
      (tierCWordEncodeFundingProfile 131072) ≤ physical) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_encode_vec_u64") ∧
      s.physMemAvail = physical ∧
      s.mem ⊨ (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ)
        values (List.replicate 40 0) false).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp }
  let args : CallMemory → List (Reg × BitVec 64) := fun m =>
    [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length), (.x2, m.output)]
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_encode_vec_u64"
  have hbytes : (u64Slice values).length = 1048576 := by rw [Proofs.u64Slice_length, hwords]
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (List.replicate 40 0 ++ u64Slice values)
    (word_encode_layout _ (by rw [List.length_append, List.length_replicate, hbytes])) pc (args call)
  let s := { modelState mem pc (args call) with physMemAvail := physical }
  have ha : ArgsFit (args call) := by dsimp only [args]; rw [hwords]; decide +kernel
  have hborrow : tierCBorrowDomain call.input (8 * values.length) 8 := by
    dsimp only [call]
    rw [hwords]
    unfold tierCBorrowDomain
    decide +kernel
  have hpay := Proofs.u64PayloadLength_bound values
  have hpaylt : Proofs.u64PayloadLength values < 2^64 := by omega
  have hhead := Proofs.headerLength_bounds true (BitVec.ofNat 64 (Proofs.u64PayloadLength values))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpaylt] at hhead
  have hsize : (encodeVecU64Result (values.map BitVec.toNat)).length < 2^63 := by
    change listLengthU64 (values.map BitVec.toNat) < 2^63
    rw [Proofs.listLengthU64_model]
    omega
  have hfit : TierCFundingResourcesFit (modelContext γ) (tierCWordEncodeFundingProfile values.length) s := by
    rw [hwords]
    refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
    · change tierCFundingPhysicalReserve (modelContext 0) (tierCWordEncodeFundingProfile 131072) ≤ physical
      exact hphysical
    · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
      intro iv he
      subst iv
      decide +kernel
    · change tierCProfileVirtualReserve (modelContext 0) (tierCWordEncodeProfile 131072) ≤ 2^48
      decide +kernel
  have hm1 : mem ⊨ pointsToBytes call.input ((u64Slice values).map UInt8.toBitVec) ∗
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
  · simp only [tierCEncodeWordsSpec, tierCHeapCallSpec, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append, satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (args call) ha, ⟨hborrow, hsize, by intro _; simp⟩,
      rfl, by decide +kernel, (by intro _; decide +kernel), hfit⟩, ?_⟩
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState, u64Slice] using hm'

/-- Preserve the previous complete call witness. -/
theorem word_encode_witness (values : List (BitVec 64)) (hwords : values.length = 131072) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_encode_vec_u64") ∧
      s.physMemAvail = 167772160 ∧
      s.mem ⊨ (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ)
        values (List.replicate 40 0) false).pre call s :=
  word_encode_witness_at values hwords 167772160 (by decide +kernel)

/-- A complete loaded-code, initialized-heap, owned input/output and ABI
witness at 1 MiB needs only 96 MiB of available physical memory. -/
theorem word_encode_witness_96mib (values : List (BitVec 64)) (hwords : values.length = 131072) :
    let call : CallMemory :=
      { input := modelCall.output + 40#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_encode_vec_u64") ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ)
        values (List.replicate 40 0) false).pre call s :=
  word_encode_witness_at values hwords 100663296 (by decide +kernel)

end CaseStudies.AlloyRlp.NonVacuityMib
