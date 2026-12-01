module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeWrapperEmpty
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeSuccessModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual original empty-list decoder with precisely the reviewed pre/post,
typed dangling-eight output, all8192 scratch bytes and unchanged heap context. -/
theorem tierCVecU64_decode_empty_reviewed [RlpTierCHeapPlaced]
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (suffix : List UInt8) (hbytes : bytes = 192 :: suffix) (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      := by
  dsimp only
  have hresult : decodeVecU64Result bytes = { consumed := 1 } := by
    simp [hbytes, decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
      decodeBytes, decodeHeader, explicitHeader, Except.mapError, Except.bind, Bind.bind,
      decodeUIntItems, heapWordResult]
  unfold tierCFreshSpec tierCHeapCallSpec
  rw [hresult]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
  have hbound : bytes.length < 2^64 := by have hh := hdomain.1.2.2.1; omega
  have ht := tierCVecU64_decode_wrapper_empty { h with iface := mallocngIface } s0 suffix
    m.input m.output (by simpa only [hbytes] using hbound) hpc hrun hsp hx0
    (by simpa only [hbytes] using hx1) hx2 hcl
  dsimp only at ht
  rw [← hbytes] at ht
  have hinit : initial.length = 40 := hdomain.2
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6832 ∗ tierCHeapLibraryData nestedMpl))) ?_
  · rw [← tierCAllocator_env_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [memRegion_split_sub s0.sp 8192 6832 1360]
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
    rw [memRegion_split_sub s0.sp 8192 6832 1360]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
