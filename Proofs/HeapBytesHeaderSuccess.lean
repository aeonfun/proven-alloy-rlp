module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.HeapBytesMarkerReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
public import CaseStudies.AlloyRlp.Proofs.PayloadModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- Complete nonempty string decode over the actual program. The sparse
allocator address record remains explicit until concrete-interface transport. -/
theorem heapBytes_header_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (s0 : State)
    (bytes payload : List UInt8) (header : Header) (off : Nat) (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = false)
    (hpay : (bytes.drop off).take header.payloadLength = payload) (hne : payload ≠ [])
    (hn : bytes.length < 2^59) (hmax : heapMaxRequest bytes.length ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((inputBytes p bytes ∗ memRegion (s0.sp - 8192#64) 8192) ∗ memRegion out 40 ∗
        heapLibraryData heapMpl ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64,
          (MallocngInitBlock h.iface h.γ).pureWf data (payload.length, payload.map UInt8.toBitVec) ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 8192#64) 8192 ∗
            pointsToBytes out ((heapRecord data.toNat payload.length
              ⟨payload, payload.length, off + header.payloadLength, 0⟩).map UInt8.toBitVec) ∗
            (MallocngInitBlock h.iface h.γ).interp data (payload.length, payload.map UInt8.toBitVec) ∗
            heapLibraryData heapMpl ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart
              (mallocngAllocBudget true payload.length h.budget) h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h bytes.length s0 sf⌝) := by
  dsimp only
  have hbounds := decodeHeader_bounds bytes header off ho
  have hlenpay : payload.length = header.payloadLength := by
    rw [← hpay]
    simp only [List.length_take, List.length_drop]
    omega
  have hpos : 0 < payload.length := List.length_pos_iff.mpr hne
  have hnonempty : 0 < header.payloadLength := by omega
  have hbytes : bytes.length < 2^64 := by omega
  have hpaylen : payload.length < 2^63 := by omega
  have hpaytotal : payload.length ≤ bytes.length := by omega
  have hreq : payload.length ≤ MallocngMaxAllocSize := by
    unfold heapMaxRequest at hmax
    omega
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hprefix : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
  have hsplit : bytes = preBytes ++ (payload ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = preBytes ++ ((bytes.drop off).take header.payloadLength ++ suffix) := by
        exact congrArg (fun xs => preBytes ++ xs)
          (List.take_append_drop header.payloadLength (bytes.drop off)).symm
      _ = _ := by rw [hpay]
  have hinput : inputBytes p bytes = inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off) payload ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix := by
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append,
      List.length_map, hprefix]
  have hsuffix : suffix.length = bytes.length - off - header.payloadLength := by
    simp only [suffix, List.length_drop]
  have hcount : suffix.length ≤ bytes.length := by omega
  have hconsumed : bytes.length - suffix.length = off + header.payloadLength := by omega
  have henter := heapBytes_nonempty_enter s0 bytes header off p out ho hl hnonempty hbytes
    hpc hrun hsp hx0 hx1 hx2
  have henter' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC9.rebase heapPl9.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧ heapBytesEntryRegs s0 sm out
          (p + BitVec.ofNat 64 off) bytes.length header.payloadLength
          (bytes.length - off - header.payloadLength))
        (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 64 ∗
          heapBytesSavedRegs (s0.sp - 128#64) s0)) :=
    SepWP.mono (heapVecU8_with_steps henter)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl9.base + 60#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono henter' (fun _ _ _ _ hp => hp))
    (F := memRegion out 40 ∗ memRegion (s0.sp - 8192#64) 8064 ∗ heapLibraryData heapMpl ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        h.tp h.brkStart h.budget h.dynamicIvs s0) ?_ ?_
  · rw [memRegion_split_sub s0.sp 8192 8064 128]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, hfpm, h19m, h20m, h21m, h22m, h23m,
      h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by
      unfold State.spAligned at *
      rw [hspm]
      bv_arith
    have hentrysp : s0.sp = sm.sp + 128#64 := by rw [hspm]; bv_lin
    have hfp : sm.readReg64 .fp = sm.sp + 64#64 := by rw [hfpm, hspm]; bv_lin
    have hg := heapBytes_marker_return h hAlloc s0 sm out (p + BitVec.ofNat 64 off) payload
      bytes.length suffix.length hne hpaylen hreq hcount hpaytotal hpcm hrunm hspal hentrysp
      hclm hfp h19m (by simpa only [hlenpay] using h20m) h21m
      (by simpa only [hsuffix] using h22m) h23m h24m h25m h26m h27m h28m hvecm
    dsimp only at hg
    have hscratch : memRegion (s0.sp - 8192#64) 8064 =
        memRegion (s0.sp - 8192#64) 7040 ∗ stackFrameAt sm.sp mallocngStackBytes := by
      rw [show (8064 : Nat) = 7040 + 1024 by decide,
        memRegion_split _ 7040 1024 (by decide), stackFrameAt_eq_memRegion sm.sp mallocngStackBytes]
      congr 2
      rw [hspm]
      simp only [mallocngStackBytes]
      bv_lin
    let frame := inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix ∗
      memRegion (s0.sp - 8192#64) 7040
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := frame)
      (SepWP.mono hg (fun _ _ _ _ hp => hp) ?_) ?_)
    · rw [hinput, hscratch, hspm, ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart
        h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      simp only [frame]
      sep_entail
    · intro sf R hs hp
      simp only [satisfies_pure_sepConj] at hp ⊢
      exact ⟨heapAllocatorTerminalOom_prefix heapMpl h bytes.length
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps (heapOom_noOrphan_of_perm _ hvm.2.1) hp.1, hp.2⟩
    · intro sf R hpcf hrunf hf
      apply SepWP.done hpcf hrunf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, hwf, hR⟩
      have hproc : MallocngProcPreserved s0 sf :=
        ⟨hprocf.1.trans hprocm.1, hprocf.2.1.trans hprocm.2.1,
          hprocf.2.2.1.trans hprocm.2.2.1, hprocf.2.2.2.1.trans hprocm.2.2.2.1,
          hprocf.2.2.2.2.1.trans hprocm.2.2.2.2.1,
          hprocf.2.2.2.2.2.1.trans hprocm.2.2.2.2.2.1,
          hprocf.2.2.2.2.2.2.trans hprocm.2.2.2.2.2.2⟩
      refine ⟨h0f, hspf, hcsf, hproc, data, hwf, ?_⟩
      apply Entails.trans (sepConj_mono_left hR)
      rw [hconsumed, hspm, heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
        (mallocngAllocBudget true payload.length h.budget) h.dynamicIvs s0 sm sf hvm.2.1]
      rw [hinput, memRegion_split_sub s0.sp 8192 8064 128, hscratch]
      simp only [frame, hspm]
      unfold inputBytes
      sep_entail

end CaseStudies.AlloyRlp.Proofs
