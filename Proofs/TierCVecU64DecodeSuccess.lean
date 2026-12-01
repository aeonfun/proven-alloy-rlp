module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeWrapperSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeSuccessModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original actual word-vector decoder entry, every successful nonempty reviewed
result, all real allocations and canonical header paths through full RET, with
precisely the existing reviewed pre and success post. Genuine reachable stock
OOM is retained internally; this is not a final total-return export. -/
theorem tierCVecU64_decode_success_reviewed_resources [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (values : List Nat) (consumed : Nat) (ho : decodeVecU64 bytes = .ok (values, consumed))
    (hne : values ≠ []) (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜TierCU64AppendResourceOom mallocngIface h.γ h.tp h.brkStart 0 [] values h.budget s0 sf⌝) := by
  dsimp only
  have hresult : decodeVecU64Result bytes = ⟨(values.map wordLE).flatten, values.length, consumed, 0⟩ := by
    simp only [decodeVecU64Result, ho, heapWordResult]
  unfold tierCFreshSpec tierCHeapCallSpec
  rw [hresult]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
  have hbound : bytes.length < 2^64 := by have hh := hdomain.1.2.2.1; omega
  obtain ⟨header, off, hh, hl, hused, hi⟩ := tierCVecU64_decode_success_cases bytes values consumed ho
  have hbounds := decodeHeader_bounds bytes header off hh
  let payload := (bytes.drop off).take header.payloadLength
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hpaylen : payload.length = header.payloadLength := by
    simp only [payload, List.length_take, List.length_drop]; omega
  rw [tierC_decode_size_of_list bytes header off hh hl, ← hpaylen] at hfit
  have hprelen : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
  have hsplit : bytes = preBytes ++ (payload ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = _ := congrArg (fun xs => preBytes ++ xs) (List.take_append_drop header.payloadLength (bytes.drop off)).symm
  have ht := tierCVecU64_decode_wrapper_success_resources { h with iface := mallocngIface } hAlloc s0
    bytes preBytes payload suffix header off values m.input m.output hsplit hprelen hpaylen.symm
    hh hl hi hne hbound hfit hpc hrun hsp hx0 hx1 hx2 hcl
  dsimp only at ht
  rw [hpaylen, ← hused] at ht
  have hinit : initial.length = 40 := hdomain.2
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6832 ∗ tierCHeapLibraryData nestedMpl))) ?_ (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6832 1360]
    apply Entails.trans (sepConj_mono_left (sepConj_mono_right hmem))
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, hQ'⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left hQ')
    apply Entails.sepExists_right (tierCU64AppendRunBudget 0 [] values h.budget)
    apply Entails.pure_right ⟨h0f, hprocf⟩
    rw [← tierCAllocator_postEnv_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6832 1360]
    sep_entail

/-- Previous internal outcome follows by forgetting the exact accepted-prefix resources. -/
theorem tierCVecU64_decode_success_reviewed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (values : List Nat) (consumed : Nat) (ho : decodeVecU64 bytes = .ok (values, consumed))
    (hne : values ≠ []) (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_decode_success_reviewed_resources hAlloc h s0 m bytes initial values consumed ho hne hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
