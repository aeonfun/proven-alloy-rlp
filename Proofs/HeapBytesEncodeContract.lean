module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeAlloc
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Concrete

public import CaseStudies.AlloyRlp.Proofs.HeapOomSnapshot

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapBytesEncode_scratch (sp : BitVec 64) :
    memRegion (sp - 8192#64) 8192 =
      memRegion (sp - 8192#64) 7056 ∗
        stackFrameAt (sp - 112#64) mallocngStackBytes ∗
        memRegion (sp - 112#64) 112 := by
  rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide)]
  change memRegion (sp - 8192#64) 8192 =
    memRegion (sp - 8192#64) 7056 ∗ memRegion (sp - 112#64 - 1024#64) 1024 ∗
      memRegion (sp - 112#64) 112
  rw [memRegion_split_sub sp 8192 7056 1136,
    memRegion_split_sub sp 1136 1024 112]
  rw [show sp - 112#64 - 1024#64 = sp - 1136#64 by bv_lin]

theorem heapBytesEncode_record (out data : BitVec 64) (bytes : List UInt8) :
    heapBytesEncodeRecord out data (encodeBytes bytes).length (encodeBytes bytes).length =
      pointsToBytes out ((heapRecord data.toNat (encodeBytes bytes).length
        (encodeBytesVecResult bytes)).map UInt8.toBitVec) := by
  change _ = pointsToBytes out ((heapRecord data.toNat (encodeBytes bytes).length
    ⟨encodeBytes bytes, (encodeBytes bytes).length, 0, 0⟩).map UInt8.toBitVec)
  rw [heap_record_success]
  rfl

/-- The exact reviewed all-input heap contract at the shipped allocator
interface. All encoder instructions, both copies and unreachable reserve/error
branches are discharged by the preceding machine proofs. -/
theorem heapBytesEncode_concrete_placed [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract mallocngIface heapMpl) (bytes initial : List UInt8) :
    let h : HeapContext := { ctx with iface := mallocngIface }
    let prog := heapPC13.rebase heapPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_bytes_vec")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes))) := by
  dsimp only
  let h : HeapContext := { ctx with iface := mallocngIface }
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes)))
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hsp0 : s0.sp = a.sp := by assumption
  have hfit : HeapResourcesFit h bytes.length s0 := by assumption
  have hb := heap_resource_input_bound h bytes.length s0 hfit
  have hrequest := heapBytesEncode_request h bytes s0 hfit
  have hwireNat : (BitVec.ofNat 64 (encodeBytes bytes).length).toNat =
      (encodeBytes bytes).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen : initial.length = 40 := by assumption
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => rw [show heapScratchBytes = 8192 by rfl, heapBytesEncode_scratch]
  have hp := heapBytesEncode_prefix s0 bytes a.input a.output hb
    (by wp_norm_lhs) (by assumption) (by assumption) (by assumption) hx0 hx1 hx2
  have hp' : SepWP _ _ _ _
      (sepPost (fun sa => Steps (heapPC13.rebase heapPl13.base (fun _ => none)) s0 sa ∧
        ProofLib.NonSyscallPreserved s0 sa ∧
        (heapBytesEncodeEntryRegs s0 sa a.input a.output bytes.length (encodeBytes bytes).length ∧
          sa.readReg64 .x0 = BitVec.ofNat 64 (encodeBytes bytes).length ∧
          sa.readReg64 .lr = heapPl13.base + 104#64))
        (inputBytes a.input bytes ∗ heapBytesEncodeFrame (s0.sp - 112#64) s0)) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) ‹_›
  refine SepWP.bind_sepPost (SepWP.mono hp' (fun _ _ _ _ hp => hp))
    (F := memRegion a.output 40 ∗ memRegion (a.sp - 8192#64) 7056 ∗
      stackFrameAt (a.sp - 112#64) mallocngStackBytes ∗ heapLibraryData heapMpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0) (by rw [hsp0]; sep_frame) ?_
  intro sa hpca hruna ha
  rcases ha with ⟨hsteps, hvm, hregs, h0a, hlra⟩
  have hproca : MallocngProcPreserved s0 sa := hregs.2.2.2.2.2.2.2.2.2.2.2.2.2
  apply SepWP.done hpca hruna
  intro hcla
  have hc := heapBytesEncode_malloc_resume hAlloc h.γ s0 sa bytes a.input a.output
    h.tp h.brkStart h.budget h.dynamicIvs hb (Nat.le_trans hrequest.2.1 hfit.1)
    hpca hruna (by assumption) hregs h0a hlra hcla
  dsimp only at hc
  have hc := heap_sepWP_oom_fact hc
    (φ := sa.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs heapMpl)
      h.tp h.brkStart h.budget h.dynamicIvs sa) (by
      intro R hm
      exact heap_satisfies_left (heap_satisfies_left (heap_satisfies_left hm)))
  refine SepWP.mono (SepWP.weaken_pre ?_
    (heapVecU8_frame hc (F := memRegion (a.sp - 8192#64) 7056 ∗ heapLibraryData heapMpl))) ?_ ?_
  · rw [hregs.1, hsp0,
      ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget
        h.dynamicIvs s0 sa hproca hvm.2.2.1,
      ← heapAllocator_env_base_match]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Pf, ⟨hret, hspf, hcsf, hprocf, data, hne, hwrap, hPf⟩, hQ⟩
    refine ⟨?_, ?_, hcsf⟩
    · intro hm
      have hm' := Satisfies.mono (sepConj_mono_left hQ) hm
      have hm'' := Satisfies.mono (sepConj_mono_left (sepConj_mono_left hPf)) hm'
      have hout : heapSuccessFrame h heapMpl a bytes (encodeBytes bytes) data 1
          (encodeBytes bytes).length (encodeBytes bytes).length 0
          (mallocngAllocBudget true (encodeBytes bytes).length h.budget) s0 sf ⊢
          (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1
            (encodeBytesVecResult bytes)).post a s0 sf := by
        exact heap_success_post h heapMpl a bytes initial (encodeBytes bytes) data 1
          (encodeBytes bytes).length (encodeBytes bytes).length 0
          (mallocngAllocBudget true (encodeBytes bytes).length h.budget)
          (by simp) (by omega) hne (by omega) (by simpa using Nat.le_of_lt hwrap)
          (by rfl) (by omega) (by simpa using hrequest.2.1)
          (by simpa using (heapBudgetPost_alloc h bytes.length (encodeBytes bytes).length
            hrequest.1 hrequest.2.1)) hret hprocf
      apply Satisfies.mono (sepConj_mono_left hout)
      rw [heapSuccessFrame_flat, heap_record_success,
        show heapScratchBytes = 8192 by rfl, heapBytesEncode_scratch]
      unfold heapBytesEncodeRecord at hm''
      simp only [Nat.one_mul, Nat.sub_self, memRegion_zero, sepConj_emp,
        heapVecU8_postEnv_prefix _ _ _ _ _ _ _ s0 sa sf hvm.2.1,
        ← heapAllocator_postEnv_base_match, hsp0, hregs.1] at hm'' ⊢
      exact Satisfies.mono (by sep_entail) hm''
    · exact hspf
  · intro sf R hs ho
    simp only [sepConj_assoc, satisfies_pure_sepConj] at ho ⊢
    exact ⟨heapAllocatorTerminalOom_malloc heapMpl h bytes.length s0 sa sf
      (BitVec.ofNat 64 (encodeBytes bytes).length) h.budget
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
      hsteps hruna hpca h0a
      (by simpa only [hwireNat] using hrequest.2.1)
      (Nat.le_max_left _ _) (Nat.le_max_left _ _) ⟨h.dynamicIvs, ho.1, heapOom_noOrphan_of_perm _ hvm.2.1⟩ (by simpa only [hwireNat] using ho.2.1), ho.2.2⟩

/-- All legal placements and all byte strings, with the single reviewed
allocator premise and the exact reviewed result and abnormal outcomes. -/
theorem heapBytesEncode_concrete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_bytes_vec"
      (fun mpl => heapCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes)) := by
  refine ⟨by decide, 13, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapBytesEncode_concrete_placed ctx (hAlloc mpl hpl) bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_encode_bytes_vec" = heapPl13.base := by
    have hlook : lookupBlockSym "rlp_encode_bytes_vec" alloyRlpHeapMultiLib.blocks =
        some (13, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl13, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC13.rebase heapPl13.base (fun _ => none)) heapPl13.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC13_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
