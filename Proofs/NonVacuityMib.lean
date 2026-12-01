module
public import CaseStudies.AlloyRlp.Proofs.NonVacuityModel
public import CaseStudies.AlloyRlp.Proofs.ListModel
public import CaseStudies.AlloyRlp.Proofs.HeaderRawCallSpec
public import CaseStudies.AlloyRlp.Proofs.TierCRawResources

/-! Complete 1 MiB raw-decoder and borrowed-word precondition witnesses. The memory contains
all loaded code, stock allocator initialization, caller scratch and the full
input slice. The word-length call leaves its unused output pointer zero;
the raw call owns a separate 56-byte output before its input. Both slices
use the model's large caller data region, avoiding the default 4 KiB gap. All finite layout and resource checks use the Lean kernel. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuityMib
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.NonVacuity CaseStudies.AlloyRlp.Proofs.PremiseChecks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000
set_option Elab.async false

theorem layout (initial : List UInt8) (hi : initial.length = 1048576) :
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

theorem word_length_witness (values : List (BitVec 64)) (hwords : values.length = 131072) :
    let call : CallMemory := { input := modelCall.output, output := 0#64, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_length_vec_u64") ∧
      s.physMemAvail = 67108864 ∧
      s.mem ⊨ (tierCEncodeWordsSpec allocatorTierCValidPlacement (modelContext γ) values [] true).pre call s := by
  dsimp only
  let call : CallMemory := { input := modelCall.output, output := 0#64, sp := modelSp }
  let args : CallMemory → List (Reg × BitVec 64) := fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)]
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_length_vec_u64"
  have hbytes : (u64Slice values).length = 1048576 := by rw [Proofs.u64Slice_length, hwords]
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (u64Slice values)
    (layout _ hbytes) pc (args call)
  let s := { modelState mem pc (args call) with physMemAvail := 67108864 }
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
  have hfit : TierCRawResourcesFit (modelContext γ) values.length s := by
    rw [hwords]
    refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
    · change tierCRawPhysicalCharge (modelContext 0) 131072 +
        tierCRawStepReserve (modelContext 0) 131072 ≤ 67108864
      decide +kernel
    · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
      intro iv he
      subst iv
      decide +kernel
    · change tierCRawVirtualReserve (modelContext 0) 131072 ≤ 2^48
      decide +kernel
  have hm' : mem ⊨ inputBytes call.input (u64Slice values) ∗
      memRegion (modelSp - 8192#64) 8192 ∗
      libraryData alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement ∗
      MallocngEnv mallocngIface γ (heapMallocngAddrs allocatorTierCValidPlacement)
        modelTp modelBrk mallocngZeroBudget [] s := by
    simp only [callerData, inputBytes, List.map_nil, pointsToBytesRO_nil,
      emp_sepConj, sepConj_assoc] at hm
    exact Satisfies.pointsToBytes_to_ro hm
  refine ⟨γ, s, allocatorTierCValidPlacement_placeable, hcl, ?_, rfl, ?_⟩
  · exact ⟨rfl, rfl, by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel⟩
  · simp only [tierCEncodeWordsSpec, tierCHeapCallSpec, Bool.true_eq_false,
      ↓reduceIte, List.append_nil, sepConj_emp, false_implies, and_true,
      satisfies_pure_sepConj]
    refine ⟨⟨modelState_args mem pc (args call) ha, ⟨hborrow, hsize⟩,
      rfl, by decide +kernel, (by intro h; contradiction), hfit⟩, ?_⟩
    simpa only [libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState, u64Slice] using hm'

theorem raw_layout (initial : List UInt8) (hi : initial.length = 1048632) :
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

theorem raw_witness (bytes : List UInt8) (hbytes : bytes.length = 1048576) :
    let call : CallMemory :=
      { input := modelCall.output + 56#64, output := modelCall.output, sp := modelSp };
    ∃ (γ : GhostName) (s : State),
      alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      alloyRlpTierCHeapMultiLib.CodeLoaded allocatorTierCValidPlacement s.mem ∧
      AapcsEntry s (alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_header_decode_raw") ∧
      s.physMemAvail = 100663296 ∧
      s.mem ⊨ (Proofs.Raw.rawResourceSpec allocatorTierCValidPlacement (modelContext γ)
        bytes (List.replicate 56 0) (decodeRawResult bytes)
        (fun h _ => TierCRawCallResourcesFit h bytes)).pre call s := by
  dsimp only
  let call : CallMemory :=
    { input := modelCall.output + 56#64, output := modelCall.output, sp := modelSp }
  let pc := alloyRlpTierCHeapMultiLib.fnAddr allocatorTierCValidPlacement "rlp_header_decode_raw"
  obtain ⟨γ, mem, hcl, hc, hm⟩ := initialized_model _ _ [] (List.replicate 56 0 ++ bytes)
    (raw_layout _ (by rw [List.length_append, List.length_replicate, hbytes])) pc (decoderArgs bytes call)
  let s := { modelState mem pc (decoderArgs bytes call) with physMemAvail := 100663296 }
  have ha : ArgsFit (decoderArgs bytes call) := by
    simp only [decoderArgs]
    rw [hbytes]
    decide +kernel
  have hborrow : tierCBorrowDomain call.input bytes.length 1 := by
    rw [hbytes]
    unfold tierCBorrowDomain
    decide +kernel
  have hfit : TierCRawResourcesFit (modelContext γ) (decodeRawResult bytes).spans.length s := by
    have hcount : (decodeRawResult bytes).spans.length ≤ 1048576 := by
      have hh := Proofs.raw_spans_length_le bytes
      omega
    apply Proofs.tierCRawResourcesFit_mono _ _ 1048576 _ hcount
    refine ⟨by decide +kernel, ?_, model_covered γ mem hc, ?_, ?_⟩
    · change tierCRawPhysicalCharge (modelContext 0) 1048576 +
        tierCRawStepReserve (modelContext 0) 1048576 ≤ 100663296
      decide +kernel
    · simp only [modelContext, List.mem_cons, List.not_mem_nil, or_false]
      intro iv he
      subst iv
      decide +kernel
    · change tierCRawVirtualReserve (modelContext 0) 1048576 ≤ 2^48
      decide +kernel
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
      rfl, by decide +kernel, (by intro _; decide +kernel), Or.inr hfit⟩, ?_⟩
    simpa only [inputBytes, libraryData, tierCHeapLibraryData, modelContext, heapScratchBytes,
      sepConj_assoc, s, call, modelState] using hm'


end CaseStudies.AlloyRlp.NonVacuityMib
