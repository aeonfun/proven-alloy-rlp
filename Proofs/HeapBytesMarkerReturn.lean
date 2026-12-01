module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesAllocated
public import CaseStudies.AlloyRlp.Proofs.HeapBytesAllocPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTerminalOom

public import CaseStudies.AlloyRlp.Proofs.HeapOomSnapshot

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

/-- Real marker call, malloc normal/OOM alternatives, exact copy/conversions,
ABI stores and RET. OOM witnesses the actually reached allocator entry. -/
theorem heapBytes_marker_return [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (entry s0 : State)
    (out cursor : BitVec 64) (payload : List UInt8) (total suffix : Nat)
    (hn : payload ≠ []) (hlen : payload.length < 2^63)
    (hreq : payload.length ≤ MallocngMaxAllocSize) (hcount : suffix ≤ total) (hpayload : payload.length ≤ total)
    (hpc : s0.pc = heapPl9.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hentrysp : entry.sp = s0.sp + 128#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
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
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h total s0 sf⌝) := by
  dsimp only
  have hbound : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let frame := (MallocngEnv h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
      h.budget h.dynamicIvs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
    (inputBytes cursor payload ∗ memRegion out 40 ∗ memRegion s0.sp 64 ∗
      heapBytesSavedRegs s0.sp entry ∗ heapLibraryData heapMpl)
  have hrequest := heapVecU8_with_steps
    (heapBytes_malloc_request s0 (BitVec.ofNat 64 payload.length) hpc hrun hsp hcl hx20)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) hcl
  refine SepWP.weaken_pre (by simp only [emp_sepConj]; exact Entails.refl _)
    (heapVecU8_seq_frame (F := frame) (SepWP.mono hrequest (fun _ _ _ _ hp => hp) ?_) ?_)
  · intro sf R hs hp
    exact False.elim (not_satisfies_false_sepConj hp)
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, ⟨⟨h0m, hspm, hlrm, hcsm, hprocm⟩, hQ⟩⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    rcases hcsm with ⟨hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hcfp, hcv⟩
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have hentrysp' : entry.sp = sm.sp + 128#64 := by rw [hspm]; exact hentrysp
    have ht := heapBytes_malloc_tail h hAlloc entry sm out cursor payload total suffix
      hn hlen hreq hcount hpcm hrunm hspal hentrysp' hlrm hclm h0m
      (by rw [hcfp, hfp, hspm])
      (hc19.trans hx19) (hc20.trans hx20) (hc21.trans hx21) (hc22.trans hx22) (hc23.trans hx23)
      (hc24.trans hx24) (hc25.trans hx25) (hc26.trans hx26) (hc27.trans hx27) (hc28.trans hx28)
      (hcv.trans hv)
    dsimp only at ht
    have ht := heap_sepWP_oom_fact ht
      (φ := sm.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs heapMpl)
      h.tp h.brkStart h.budget h.dynamicIvs sm) (by
        intro R hm
        exact heap_satisfies_left (heap_satisfies_left (heap_satisfies_left hm)))
    refine SepWP.mono (SepWP.weaken_pre ?_ ht) ?_ ?_
    · apply Entails.trans (sepConj_mono_left hQ)
      simp only [emp_sepConj, frame]
      rw [hspm, ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget
        h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      exact Entails.refl _
    · intro sf Pf hpcf hrunf hf
      rcases hf with ⟨h0, hspf, hcsf, hprocf, data, hwf, hP⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨h0, hspf, hcsf, hproc, data, hwf, ?_⟩
      simpa only [hspm, heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
        (mallocngAllocBudget true payload.length h.budget) h.dynamicIvs s0 sm sf hvm.2.1] using hP
    · intro sf R hs hp
      simp only [sepConj_assoc, satisfies_pure_sepConj] at hp ⊢
      refine ⟨heapAllocatorTerminalOom_malloc heapMpl h total s0 sm sf
        (BitVec.ofNat 64 payload.length) h.budget
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
        hsteps hrunm hpcm h0m ?_ ?_ (Nat.le_max_left _ _) ⟨h.dynamicIvs, hp.1, heapOom_noOrphan_of_perm _ hvm.2.1⟩
        (by simpa only [hbound] using hp.2.1), hp.2.2⟩
      · rw [hbound]
        unfold heapMaxRequest
        omega
      · exact Nat.le_max_left _ _

end CaseStudies.AlloyRlp.Proofs
