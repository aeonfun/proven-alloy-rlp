module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeWrapperHeaderError
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeSuccessModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every reviewed malformed or non-list outer header executes from original
wrapper entry with the exact reviewed pre/error post, all8192 scratch bytes,
library data, unchanged budget and no-orphan environment. No allocator premise
is needed on this allocation-free path. -/
theorem tierCVecU64_decode_header_error_reviewed [RlpTierCHeapPlaced]
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (e : DecodeError) (he : decodeBytesList bytes = .error e) (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      := by
  dsimp only
  have hresult := tierCU64_header_error_model bytes e he
  unfold tierCFreshSpec tierCHeapCallSpec
  rw [hresult]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
  have hbound : bytes.length < 2^64 := by have hh := hdomain.1.2.2.1; omega
  have ht := tierCVecU64_decode_wrapper_header_error { h with iface := mallocngIface } s0 bytes e he
    m.input m.output hbound hpc hrun hsp hx0 hx1 hx2 hcl
  dsimp only at ht
  have hinit : initial.length = 40 := hdomain.2
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6832 ∗ tierCU64DataFrame nestedMpl))) ?_
  · rw [← tierCAllocator_env_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6832 1360, tierCU64_data]
    apply Entails.trans (sepConj_mono_left (sepConj_mono_right hmem))
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, hQ'⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left hQ')
    apply Entails.sepExists_right h.budget
    apply Entails.pure_right ⟨h0f, hprocf⟩
    rw [← tierCAllocator_postEnv_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6832 1360, tierCU64_data]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
