module

public import CaseStudies.AlloyRlp.Proofs.HeapStringAlloc
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Invoke the real extracted malloc entry from the decoder, retaining its
terminal OOM predicate rather than postulating successful allocation. -/
theorem heapString_malloc_call [RlpHeapPlaced]
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl) (γ : GhostName)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := heapMallocngAddrs heapMpl
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
            MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
          VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := heapVecU8_malloc_cross hAlloc γ
    (heapPC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  rw [← heapAllocatorMallocSpec_reviewed] at hcall
  refine SepWP.call_subroutine_frame hcall
    (x := (req, s0.sp, tp, brkStart, b, ivs)) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hcl, hx0,
      SizeT, SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, sepConj_emp]
    rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hpure, haccount⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, ?_⟩
    apply Entails.pure_right ⟨hpure.1, hpure.2.1, hpure.2.2, haccount⟩
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hreq] using hm


/-- The actual successful discriminant branch, including the marker and stock
malloc call. OOM records the real reachable allocator entry. -/
theorem heapString_allocate [RlpHeapPlaced]
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (γ : GhostName) (s0 : State) (source tp brkStart : BitVec 64) (size : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hsize : 0 < size ∧ size < 2^63) (hreq : size ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl10.base + 108#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let J := VerifiedLibraries.Mallocng.Proofs.mallocngIface
    let A := heapMallocngAddrs heapMpl
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (heapPl10.base + 136#64) s0
      ((((s0.sp + 32#64) ↦₆₄ source) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 size)) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ sf.readReg64 .x21 = BitVec.ofNat 64 size ∧ sf.readReg64 .x23 = source ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        ∃ data : BitVec 64, sf.readReg64 .x0 = data ∧ data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + size < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound size b.peakCount) s0 sf ∧
          (Q ⊢
            (((s0.sp + 32#64) ↦₆₄ source) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 size)) ∗
            (J.Block γ data size ∗ memRegion data size) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true size b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl VerifiedLibraries.Mallocng.Proofs.mallocngIface γ tp brkStart size b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) hcl
  have hpref := heapString_to_malloc s0 source size hsize hpc hrun hsp hcl
  have hpref' := heapVecU8_sepPost_with_steps hpref
  refine SepWP.bind_sepPost (SepWP.mono hpref' (fun _ _ _ _ hp => hp))
    (F := MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs heapMpl)
      tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hspm, hlrm, h0m, h21m, h23m, h19m, h20m, h22m,
    hfpm, h24m, h25m, h26m, h27m, h28m, hvm, hprocm, hbrkm, hpermm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hbound : (BitVec.ofNat 64 size).toNat = size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply heap_sepWP_with_pre
  intro hEntryPre
  have hEntryEnv : sm.mem ⊨ MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface
      γ (heapEntryMallocngAddrs heapMpl) tp brkStart b ivs sm := by
    change sm.mem ⊨ MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface
      γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs sm
    rw [← heapAllocator_env_base_match,
      ← heapVecU8_env_prefix _ γ _ tp brkStart b ivs s0 sm hprocm hbrkm]
    exact heap_satisfies_left (Satisfies.drop_left hEntryPre)
  have hcall := heapVecU8_malloc_cross hAlloc γ (heapPC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  rw [← heapAllocatorMallocSpec_reviewed] at hcall
  refine SepWP.call_subroutine_frame hcall
    (x := (BitVec.ofNat 64 size, sm.sp, tp, brkStart, b, ivs))
    (F := ((s0.sp + 32#64) ↦₆₄ source) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 size))
    hpcm hrunm hspal hlrm ?_ ?_ ?_ ?_ ?_
  · intro R hm
    have hm' : sm.mem ⊨
        (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs heapMpl)
          tp brkStart b ivs sm ∗ stackFrameAt sm.sp mallocngStackBytes) ∗
        (((s0.sp + 32#64) ↦₆₄ source) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 size)) ∗ R := by
      apply Satisfies.mono _ hm
      rw [← heapVecU8_env_prefix _ γ _ tp brkStart b ivs s0 sm hprocm hbrkm, hspm]
      sep_entail
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hclm, h0m,
      SizeT, SemType.valWf, sepConj_assoc] using hm'
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa only [hbound] using hreq)]
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hpure, haccount⟩
    apply SepWP.done hpcf hrunf
    rcases (CalleeSavedPreserved.iff_regs _ _).mp hcsf with
      ⟨h19f, h20f, h21f, h22f, h23f, h24f, h25f, h26f, h27f, h28f, hfpf, hvf⟩
    refine ⟨hspf.trans hspm, h21f.trans h21m, h23f.trans h23m,
      h19f.trans h19m, h20f.trans h20m, h22f.trans h22m, hfpf.trans hfpm,
      h24f.trans h24m, h25f.trans h25m, h26f.trans h26m, h27f.trans h27m,
      h28f.trans h28m, hvf.trans hvm, sf.readReg64 .x0, rfl, hpure.1,
      hpure.2.1, ?_, ?_, ?_⟩
    · simpa only [hbound] using hpure.2.2
    · exact heapVecU8_callAccounting_prefix hprocm hpermm (by simpa only [hbound] using haccount)
    · rw [heapVecU8_postEnv_prefix _ γ _ tp brkStart _ ivs s0 sm sf hpermm]
      simp only [hspm, hbound]
      sep_entail
  · intro R sf hs hm
    simp only [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hbound, decide_eq_true hreq, ite_true] at hm
    rw [satisfies_pure_sepConj] at hm ⊢
    exact ⟨⟨sm, heapAllocatorTerminalOom_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps,
      hrunm, Or.inl ⟨hpcm, by rw [h0m, hbound]⟩, hm.1, ⟨ivs, hEntryEnv, heapOom_noOrphan_of_perm ivs hpermm⟩⟩, Satisfies.drop_left hm.2⟩

end CaseStudies.AlloyRlp.Proofs
