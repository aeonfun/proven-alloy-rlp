module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.NestedVecFirstChildHeaderLoop
public import CaseStudies.AlloyRlp.Proofs.NestedVecFirstChildHeaderErrorModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Full actual nested decoder return for an immediate child header failure.
The complete declared payload stays borrowed and no allocation reserve is used. -/
theorem nestedVec_decode_first_child_header_error_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (header : Header) (off : Nat) (e : DecodeError)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hpos : 0 < header.payloadLength)
    (he : decodeBytesList ((bytes.drop off).take header.payloadLength) = .error e)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := nestedHeapSpec nestedMpl ctx bytes initial (decodeVecVecU8Result bytes)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      := by
  dsimp only
  have hdecode := nestedVec_first_header_error_model bytes header off e hh hl hpos he
  have hbounds := decodeHeader_bounds bytes header off hh
  have hresult : decodeVecVecU8Result bytes = { error := e.code } := by
    simp only [decodeVecVecU8Result, hdecode]
  have hcode : e.code ≠ 0 := by
    cases e <;> try decide
    rename_i err
    cases err <;> decide
  unfold nestedHeapSpec tierCHeapCallSpec
  rw [hresult]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, _⟩
  have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
  have hbound : bytes.length < 2^64 := by have hh := hdomain.1.2.2.1; omega
  let payload := (bytes.drop off).take header.payloadLength
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hpaylen : payload.length = header.payloadLength := by
    simp only [payload, List.length_take, List.length_drop]; omega
  have hprelen : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
  have hsplit : bytes = preBytes ++ (payload ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = _ := congrArg (fun xs => preBytes ++ xs) (List.take_append_drop header.payloadLength (bytes.drop off)).symm
  have hpay : payload ≠ [] := by
    intro hz
    have hs := congrArg List.length hz
    rw [hpaylen] at hs
    simp only [List.length_nil] at hs
    omega
  have hentry := pure_nestedVec_list_enter s0 bytes header off m.input m.output hh hl hpos hbound
    hpc hrun hsp hx0 hx1 hx2
  have hsuf : suffix.length = bytes.length - off - header.payloadLength := by
    simp only [suffix, List.length_drop]
  have hentry' : NestedVecHeaderEntry s0 bytes m.input m.output off payload.length suffix.length := by
    simpa only [hsuf, hpaylen] using hentry
  have ht := nestedVec_header_loop_first_header_error { h with iface := mallocngIface } hAlloc s0 bytes preBytes payload suffix
    e m.input m.output off hprelen hsplit he hpay hbound hdomain.1.2.2.2 hsp hentry' hcl
  dsimp only at ht
  have hinit : initial.length = 40 := hdomain.2
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6784 ∗ nestedDataFrame nestedMpl))) ?_
  · rw [← tierCAllocator_env_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6784 1408, nested_data]
    apply Entails.trans (sepConj_mono_left (sepConj_mono_right hmem))
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, budget, hbudget, hQ'⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left hQ')
    apply Entails.sepExists_right budget
    apply Entails.pure_right ⟨h0f, hprocf⟩
    rw [← tierCAllocator_postEnv_match]
    dsimp only
    unfold tierCNestedOutput
    rw [if_pos hcode]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6784 1408, nested_data]
    apply Entails.trans (Entails.pure_right hbudget (Entails.refl _))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
