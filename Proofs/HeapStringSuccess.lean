module

public import CaseStudies.AlloyRlp.Proofs.HeapStringPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8SuccessPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Compose the checked parsed-method path with stock allocation, copying and
the wrapper return, against every clause of the reviewed heap contract. -/
theorem heapString_parsed_success [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (bytes initial : List UInt8) (off size : Nat)
    (hbound : off + size ≤ bytes.length) (hpos : 0 < size)
    (hv : Utf8Valid ((bytes.drop off).take size))
    (hmodel : decodeStringResult bytes = ⟨(bytes.drop off).take size, size, off + size, 0⟩)
    (hbody : ∀ svc, let prog := (heapSvcPC6 svc).rebase heapPl6.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl bytes off size))) :
    let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))) := by
  dsimp only
  let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes)))
  rw [hmodel]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hsp0 : s0.sp = a.sp := by assumption
  have hstack : 8192 ≤ a.sp.toNat := by assumption
  have hb63 : bytes.length < 2^63 := by assumption
  have hb : bytes.length < 2^64 := by omega
  have hfit : HeapResourcesFit h bytes.length s0 := by assumption
  have hreq : size ≤ heapMaxRequest bytes.length := by unfold heapMaxRequest; omega
  have hi : initial.length = 40 := by assumption
  have hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem := by assumption
  have hsp : s0.spAligned = true := by assumption
  let payload := (bytes.drop off).take size
  have hplen : payload.length = size := by simp only [payload, List.length_take, List.length_drop]; omega
  have hinput : inputBytes a.input bytes =
      inputBytes (a.input + BitVec.ofNat 64 off) payload ∗
      (inputBytes a.input (bytes.take off) ∗
        inputBytes (a.input + BitVec.ofNat 64 (off + size)) (bytes.drop (off + size))) := by
    simpa only [inputBytes, ← List.map_take, ← List.map_drop, payload] using
      pointsToBytesRO_split3 a.input (bytes.map UInt8.toBitVec) off size
        (by simpa only [List.length_map] using hbound)
  have houtput : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hi] using pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl10.base + 108#64) hcl
  have hpref := heapString_parsed_prefix_preserved s0 a bytes off size hv hb hstack
    (by
      intro svc
      simp only [Program.fnAddr_rebase, heapSvcPC6_fnOff_0x0, BitVec.add_zero]
      refine subroutine_ok_mono_entails (hbody svc) ?_ ?_
      · intro m s
        simp only [MultiPlacedLib.withCodeLoaded, heapDecodeStrParsedSpec, Reg.x0, Reg.x1]
        rw [sepConj_right_comm, ← sepConj_assoc, pure_sepConj_pure, sepConj_assoc]
        exact Entails.refl _
      · intro m s sf
        exact Entails.refl _)
    hpc hrun hsp hsp0 hx0 hx1 hx2 hcl
  have hpref' := heapVecU8_with_steps hpref
  have hpref'' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC10.rebase heapPl10.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧ heapStringPrefixRegs s0 sm a bytes)
        (heapStringPrefixMemory s0 a bytes off size))
      (fun sf => (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1
        ⟨payload, size, off + size, 0⟩).onOom a s0 sf) :=
    SepWP.mono hpref' (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left houtput))
    (SepWP.bind_sepPost hpref''
      (F := MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0) (by simp only [heapScratchBytes]; sep_entail) ?_)
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hregs⟩
  unfold heapStringPrefixRegs at hregs
  rcases hregs with ⟨hspm, h19m, h20m, h24m, h25m, h26m, h27m, h28m, hvmm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm, ← hsp0]
    bv_bits
  have ha := heapString_allocated_return hAlloc h.γ s0 sm
    (a.input + BitVec.ofNat 64 off) a.output h.tp h.brkStart payload bytes.length
    (off + size) h.budget h.dynamicIvs (by rw [hplen]; omega)
    (by rw [hplen]; exact Nat.le_trans hreq hfit.1) hbound hpcm hrunm hspal hclm
    h19m h20m h24m h25m h26m h27m h28m hvmm
  dsimp only at ha
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := inputBytes a.input (bytes.take off) ∗
      inputBytes (a.input + BitVec.ofNat 64 (off + size)) (bytes.drop (off + size)) ∗
      memRegion (a.sp - 8192#64) 3984 ∗ memRegion (a.sp - 4208#64) 3072 ∗ heapLibraryData heapMpl)
    (SepWP.mono ha (fun _ _ _ _ hp => hp) ?_) ?_)
  · unfold heapStringPrefixMemory
    rw [hinput, hspm, hplen, ← heapVecU8_env_prefix _ h.γ _ h.tp h.brkStart h.budget
      h.dynamicIvs s0 sm hprocm hvm.2.2.1]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide)]
    rw [memRegion_split (a.sp - 4208#64) 3072 1024 (by decide),
      memRegion_split (a.sp - 112#64) 8 8 (by decide)]
    simp only [h]
    simp only [arm64_norm]
    sep_entail
  · intro sf Q hs ho
    simp only [heapCallSpec, satisfies_pure_sepConj] at ho ⊢
    exact ⟨heapU8GrowthOom_export_exact (by rw [hplen]; omega)
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) (heapU8GrowthOom_prefix
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        rfl hsteps (heapOom_noOrphan_of_perm _ hvm.2.1) ho.1), ho.2⟩
  · intro sf Q hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨hret, hspf, hcsf, hprocf, data, hne, halign, hwrap, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨?_, ?_, hcsf⟩
    · intro hm
      have hpost := heap_success_post h heapMpl a bytes initial payload data 1 size size
        (off + size) (mallocngAllocBudget true size h.budget)
        (by simpa only [Nat.one_mul] using hplen) (by omega) hne (Nat.mod_one _)
        (by rw [hplen] at hwrap; simpa only [Nat.one_mul] using Nat.le_of_lt hwrap)
        Iff.rfl (by omega) (by simpa only [Nat.one_mul] using hreq)
        (by simpa only [Nat.one_mul] using heapBudgetPost_alloc h bytes.length size hpos hreq)
        hret hproc
      apply Satisfies.mono (sepConj_mono_left (Entails.trans ?_ hpost)) hm
      apply Entails.trans (sepConj_mono_left hQ)
      rw [heapSuccessFrame_flat, hinput,
        heapVecU8_postEnv_prefix _ h.γ _ h.tp h.brkStart _ h.dynamicIvs s0 sm sf hvm.2.1]
      simp only [hplen, Nat.one_mul, Nat.sub_self, memRegion_zero, sepConj_emp, heapScratchBytes]
      rw [hspm]
      rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide)]
      rw [memRegion_split_sub a.sp 8192 3984 4208,
        memRegion_split_sub a.sp 4208 4096 112,
        memRegion_split (a.sp - 4208#64) 3072 1024 (by decide)]
      simp only [h]
      simp only [arm64_norm]
      sep_entail
    · rw [hspf, hspm, hsp0]
      bv_arith

end CaseStudies.AlloyRlp.Proofs
