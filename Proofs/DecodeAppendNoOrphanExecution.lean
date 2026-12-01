module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity
public import CaseStudies.AlloyRlp.Proofs.TierCAppendFundingResources
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingPost
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoOrphanWrapper
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoAllocAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 12000000
set_option Elab.async false

/- Internal operational result only. The reviewed Spec and its default-False
OOM clause are unchanged; this records the residual actual-OOM obligation. -/
def AppendNoOrphanExecutionResult [RlpTierCHeapPlaced] (ctx : HeapContext) (bytes : List UInt8)
    (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat) (oldConsumed oldError : BitVec 64)
    (m : CallMemory) (R : SepProp) (s0 sf : State) : Prop :=
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  (sf.pc = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧ sf.status = .Running ∧ CalleeSavedPreserved s0 sf ∧
    sf.mem ⊨ (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError).post m s0 sf ∗ R) ∨
  (sf.status = .OutOfMemory ∧ sf.mem ⊨
    ⌜AppendNoOrphanLoopOom tchMpl (8 * appendLoopCapacityBound capacity (tierCDecodeSize bytes) + MaxAlignedAllocAlign)
      (tierCPeakCount h (tierCDecodeSize bytes + 8 * capacity))
      capacity old.length ctx.budget ctx.dynamicIvs (tierCDecodeSize bytes) s0 sf⌝ ∗ R)

/-- Every admitted nonempty-list call either returns the exact unchanged
reviewed postcondition or reaches the recorded real allocator OOM call. -/
theorem append_nonempty_noOrphan_execution [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) (hn : 0 < header.payloadLength)
    (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hpre : s0.mem ⊨ (tierCAppendSpec tchMpl
      {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      bytes old data capacity oldConsumed oldError).pre m s0 ∗ R)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    ∃ sf, Steps ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng) s0 sf ∧
      AppendNoOrphanExecutionResult ctx bytes old data capacity oldConsumed oldError m R s0 sf := by
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  let bound := appendLoopCapacityBound capacity (tierCDecodeSize bytes)
  let peak := tierCPeakCount h (tierCDecodeSize bytes + 8 * capacity)
  have hp0 := hpre
  simp only [tierCAppendSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hp0
  rcases hp0 with ⟨⟨hargs, hdom, hsp0, hfloor, houtdom, hresource⟩, hmem⟩
  rcases hresource with hng | hresource
  · have hc := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_noalloc_placed h bytes old data capacity oldConsumed oldError hng
    dsimp only at hc
    simp only [Program.fnAddr_rebase,
      AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.tchPC11_fnOff_0x0, BitVec.add_zero] at hc
    have hpre' : s0.mem ⊨
        (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)).pre m s0 ∗ R := by
      have heq : (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)).pre m s0 ∗ R =
          ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
            ((tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError).pre m s0 ∗ R) := by
        dsimp only [MultiPlacedLib.withCodeLoaded]
        ac_rfl
      rw [heq, satisfies_pure_sepConj]
      exact ⟨hcl, hpre⟩
    obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hc m R s0 hpc hrun hpre' hsp
      ((hcl 11 (by decide)).of_base_code rfl rfl)
    refine ⟨sf, hs, ?_⟩
    rcases hout with ⟨hr, hcc, hp⟩ | ⟨_, hp⟩ | ⟨_, _, hp⟩ | ⟨_, hp⟩
    · exact Or.inl ⟨hr.1, hcc.1, hr.2.2, hcc.2, hp⟩
    all_goals exact False.elim (not_satisfies_false_sepConj hp)
  · rcases hdom with ⟨hborrow, hcount, hcost⟩
    have hshapeMem := hmem
    simp only [tierCOwnedVec, List.length_map] at hshapeMem
    have hshape :
        (((old.map BitVec.toNat).map wordLE).flatten).length = 8 * old.length ∧
        old.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
        8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 := (extract_pure hshapeMem).1
    have hresource : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (tierCDecodeSize bytes + 8 * capacity)) s0 :=
      hresource
    have hwork := tierC_decode_size_of_list bytes header off ho hl
    have hbounds := appendLoopCapacityBound_funding_resources h capacity (tierCDecodeSize bytes) s0 hresource
    have hpeak : ctx.budget.peakCount ≤ peak := Nat.le_max_left _ _
    have hlive : ctx.budget.liveCount + (if capacity = 0 then 2 else 1) ≤ peak := by
      unfold peak tierCPeakCount tierCAddedCount
      dsimp only [h]
      split <;> omega
    have hb : bytes.length < 2^64 := by have hh := hborrow.2.2.1; omega
    have hf : 1344 ≤ s0.sp.toNat := by rw [hsp0]; unfold heapScratchBytes at hfloor; omega
    have hwp := appendWrapper_list_noOrphan ctx hAlloc bound peak s0 bytes
      ((old.map BitVec.toNat).map wordLE).flatten header off m.input m.output data oldConsumed oldError
      capacity old.length ctx.budget ctx.dynamicIvs ho hl hn hshape.2.1
      (by unfold bound appendLoopCapacityBound; omega) (by unfold bound appendLoopCapacityBound; omega)
      hbounds.1 hbounds.2 hpeak hlive hb hborrow.2.2.2 hf hpc hrun hsp
      (hargs (.x0, m.input) (by simp [decoderArgs]))
      (hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs]))
      (hargs (.x2, m.output) (by simp [decoderArgs])) hcl
    let F := memRegion (m.sp - 8192#64) 6848 ∗ appendDataRest tchMpl ∗ R
    have hmem' : s0.mem ⊨
        (inputBytes m.input bytes ∗
          (m.output ↦₆₄ data) ∗ ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 old.length) ∗
          ((m.output + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((m.output + 24#64) ↦₆₄ oldConsumed) ∗ ((m.output + 32#64) ↦₆₄ oldError) ∗
          memRegion (s0.sp - 1344#64) 1344 ∗
          pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
          tierCOwnedVec h data 8 8 old.length capacity ((old.map BitVec.toNat).map wordLE).flatten ∗
          MallocngEnv h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
            h.tp h.brkStart ctx.budget ctx.dynamicIvs s0) ∗ F := by
      apply Satisfies.mono ?_ hmem
      rw [append_record, memRegion_split_sub m.sp heapScratchBytes 6848 1344, append_heap_data,
        appendAllocator_env_base_match]
      simp only [List.length_map, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      dsimp only [F, h]
      simp only [hsp0]
      sep_entail
    obtain ⟨sf, hs, hout⟩ := SepWP.to_reaches_pc hwp hmem' ((hcl 11 (by decide)).of_base_code rfl rfl)
    refine ⟨sf, hs, ?_⟩
    rcases hout with ⟨hpcf, hrunf, Q, hQ, hpure, hEnt⟩ | ⟨hoom, hOom⟩
    · apply Or.inl
      refine ⟨hpcf, hpure.2.1, hrunf, hpure.2.2.1, ?_⟩
      have he := append_growing_post ctx m bytes old data capacity oldConsumed oldError header off s0 sf Q
        ho hl hshape.2.1 hcount hcost hsp0 ⟨hpure, hEnt⟩
      apply Satisfies.mono ?_ hQ
      dsimp only [F]
      simpa only [sepConj_assoc] using (sepConj_mono_left (Q := R) he)
    · apply Or.inr
      refine ⟨hoom, ?_⟩
      simpa only [bound, peak, h, hwork] using Satisfies.drop_mid (Satisfies.drop_mid hOom)


/-- All-input operational certificate using exactly the unchanged reviewed
precondition. The remaining allocator OOM alternative prevents claiming the
final subroutineOk theorem or exporting it as proved. -/
theorem append_noOrphan_execution_all [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64)
    (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hpre : s0.mem ⊨ (tierCAppendSpec tchMpl
      {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      bytes old data capacity oldConsumed oldError).pre m s0 ∗ R)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    ∃ sf, Steps ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng) s0 sf ∧
      AppendNoOrphanExecutionResult ctx bytes old data capacity oldConsumed oldError m R s0 sf := by
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  by_cases hng : (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length ≤ capacity
  · have hc := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_noalloc_placed h bytes old data capacity oldConsumed oldError hng
    dsimp only at hc
    simp only [Program.fnAddr_rebase,
      AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.tchPC11_fnOff_0x0, BitVec.add_zero] at hc
    have hpre' : s0.mem ⊨
        (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)).pre m s0 ∗ R := by
      have heq : (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError)).pre m s0 ∗ R =
          ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
            ((tierCAppendSpec tchMpl h bytes old data capacity oldConsumed oldError).pre m s0 ∗ R) := by
        dsimp only [MultiPlacedLib.withCodeLoaded]
        ac_rfl
      rw [heq, satisfies_pure_sepConj]
      exact ⟨hcl, hpre⟩
    obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hc m R s0 hpc hrun hpre' hsp
      ((hcl 11 (by decide)).of_base_code rfl rfl)
    refine ⟨sf, hs, ?_⟩
    rcases hout with ⟨hr, hcc, hp⟩ | ⟨_, hp⟩ | ⟨_, _, hp⟩ | ⟨_, hp⟩
    · exact Or.inl ⟨hr.1, hcc.1, hr.2.2, hcc.2, hp⟩
    all_goals exact False.elim (not_satisfies_false_sepConj hp)
  · have hp0 := hpre
    simp only [tierCAppendSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hp0
    rcases hp0 with ⟨_, hmem⟩
    simp only [tierCOwnedVec, List.length_map] at hmem
    have hshape :
        (((old.map BitVec.toNat).map wordLE).flatten).length = 8 * old.length ∧
        old.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
        8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 := (extract_pure hmem).1
    cases ho : decodeHeader bytes with
    | error e =>
      apply False.elim (hng ?_)
      simpa [decodeAppendU64, decodeBytesList, decodeBytes, ho, Except.mapError, Except.bind, Bind.bind]
        using hshape.2.1
    | ok result =>
      rcases result with ⟨header, off⟩
      by_cases hl : header.list = true
      · by_cases hz : header.payloadLength = 0
        · apply False.elim (hng ?_)
          simpa [decodeAppendU64, decodeBytesList, decodeBytes, ho, hl, hz, appendUIntItems,
            Except.mapError, Except.bind, Bind.bind] using hshape.2.1
        · exact append_nonempty_noOrphan_execution ctx hAlloc bytes old data capacity oldConsumed oldError
            header off ho hl (by omega) m R s0 hpc hrun hsp hpre hcl
      · have hf : header.list = false := by cases hflag : header.list <;> simp_all
        apply False.elim (hng ?_)
        simpa [decodeAppendU64, decodeBytesList, decodeBytes, ho, hf, Except.mapError, Except.bind, Bind.bind]
          using hshape.2.1

end CaseStudies.AlloyRlp.Proofs
