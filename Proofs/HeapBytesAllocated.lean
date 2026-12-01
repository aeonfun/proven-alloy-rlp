module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesAllocatorCall
public import CaseStudies.AlloyRlp.Proofs.HeapBytesTailPreserved
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- From the real malloc entry through the complete Bytes success tail.
The allocator's genuine OOM alternative remains indexed by that entry. -/
theorem heapBytes_malloc_tail [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (entry s0 : State)
    (out cursor : BitVec 64) (payload : List UInt8) (total suffix : Nat)
    (hn : payload ≠ []) (hlen : payload.length < 2^63)
    (hreq : payload.length ≤ MallocngMaxAllocSize) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hentrysp : entry.sp = s0.sp + 128#64)
    (hlr : s0.readReg64 .lr = heapPl9.base + 72#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 payload.length)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 payload.length)
    (hx21 : s0.readReg64 .x21 = cursor)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 total)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        (inputBytes cursor payload ∗ memRegion out 40 ∗ memRegion s0.sp 64 ∗
          heapBytesSavedRegs s0.sp entry ∗ heapLibraryData heapMpl))
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64,
          (MallocngInitBlock h.iface h.γ).pureWf data (payload.length, payload.map UInt8.toBitVec) ∧
          (Q ⊢ inputBytes cursor payload ∗ memRegion s0.sp 128 ∗
            pointsToBytes out ((heapRecord data.toNat payload.length
              ⟨payload, payload.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
            (MallocngInitBlock h.iface h.γ).interp data (payload.length, payload.map UInt8.toBitVec) ∗
            stackFrameAt s0.sp mallocngStackBytes ∗ heapLibraryData heapMpl ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart
              (mallocngAllocBudget true payload.length h.budget) h.dynamicIvs s0 sf))
      (fun sf => ⌜MallocngOomCond Syscall.standard payload.length h.budget.peakCount s0 sf⌝) := by
  dsimp only
  have hbound : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcall := heapBytes_malloc_call hAlloc h.γ (BitVec.ofNat 64 payload.length)
    h.tp h.brkStart h.budget h.dynamicIvs s0 (by simpa only [hbound] using hreq)
    hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hbound, hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl9.base + 72#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hstable, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  refine SepWP.weaken_pre (sepConj_mono_left hQ) ?_
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hne, halign, hwrap, haccount⟩
  rcases hcsm with ⟨hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hcfp, hcv⟩
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hentrysp' : entry.sp = sm.sp + 128#64 := by rw [hspm]; exact hentrysp
  have heven : (sm.readReg64 .x0).getLsbD 0 = false := by
    have hmod := Nat.mod_eq_zero_of_dvd halign
    bv_bits
  have ht := heapBytes_tail_preserved entry sm out cursor (sm.readReg64 .x0) payload total suffix
    hn hlen hcount hne heven hpcm hrunm hspal hentrysp' hclm rfl
    (by rw [hcfp, hfp, hspm])
    (hc19.trans hx19) (hc20.trans hx20) (hc21.trans hx21) (hc22.trans hx22) (hc23.trans hx23)
    (hc24.trans hx24) (hc25.trans hx25) (hc26.trans hx26) (hc27.trans hx27) (hc28.trans hx28)
    (hcv.trans hv)
  have hstack : stackFrameAt s0.sp mallocngStackBytes =
      memRegion (s0.sp - 1024#64) 976 ∗ memRegion (s0.sp - 48#64) 48 := by
    rw [stackFrameAt_eq_memRegion s0.sp mallocngStackBytes (by decide)]
    change memRegion (s0.sp - 1024#64) 1024 = _
    rw [show (1024 : Nat) = 976 + 48 by decide, memRegion_split _ 976 48 (by decide)]
    congr 2
    bv_lin
  let F := h.iface.Block h.γ (sm.readReg64 .x0) payload.length ∗
    MallocngPostEnv h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
      (mallocngAllocBudget true payload.length h.budget) h.dynamicIvs s0 sm ∗
    memRegion (s0.sp - 1024#64) 976
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := F)
    (SepWP.mono ht (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [hstack]
    simp only [F, hspm]
    sep_entail
  · intro sf R hs hp
    exact False.elim (not_satisfies_false_sepConj hp)
  · intro sf R hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨hvm, ⟨⟨h0, hspf, hcsf, hprocf⟩, hR⟩⟩
    have hproc : MallocngProcPreserved s0 sf := by
      have hmproc := haccount.1
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0, hspf, hcsf, hproc, sm.readReg64 .x0, ?_, ?_⟩
    · exact ⟨hne, halign, hwrap, by simp⟩
    · apply Entails.trans (sepConj_mono_left hR)
      have he := heapVecU8_postEnv_resume h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
        (mallocngAllocBudget true payload.length h.budget) h.dynamicIvs s0 sm sf
        hprocf hvm.2.2.1 hvm.2.1
      simp only [List.length_map, Nat.sub_self, memRegion_zero, sepConj_assoc]
      refine Entails.trans ?_ (by repeat' (first | exact he | apply sepConj_mono_right))
      simp only [F, hspm]
      rw [hstack, memRegion_split (s0.sp - 48#64) 48 128 (by decide)]
      have hbase : s0.sp - 48#64 + 48#64 = s0.sp := by bv_lin
      rw [hbase]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
