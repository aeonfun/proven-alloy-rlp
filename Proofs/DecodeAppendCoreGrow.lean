module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendTypedGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- First core growth call through the actual BL, full allocator/growth
protocol and argument restoration, ready to store the pending integer. -/
theorem appendCore_grow_malloc [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (appendAllocatorHeapPlacement mpl)) (s0 : State) (vec oldData : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = tchPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 524#64) s0
      (appendRawVec vec oldData 0 0 ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        appendChildReturnStable s0 sf ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = vec ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        ∃ data : BitVec 64,
          MallocngCallAccounting 16 (MallocngStepBound 32 b.peakCount) s0 sf ∧
          (Q ⊢ appendRawVec vec data 4 0 ∗ tierCOwnedVec h data 8 8 0 4 [] ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart (mallocngAllocBudget true 32 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜AppendGrowthOom tchMpl 32 b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl7.base) hcl
  have hp := heapVecU8_sepPost_with_steps (appendCore_grow_call_preserved s0 vec hpc hrun hsp hx2)
  refine SepWP.bind_sepPost (SepWP.mono hp (fun _ _ _ _ hp => hp) (by wp_close_oom_default))
    (F := appendRawVec vec oldData 0 0 ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hnsp, hregs⟩
  rcases hregs with ⟨hspm, h0m, hlrm, h19m, h20m, h21m, h22m, h23m,
    h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hg := append_grow_malloc_typed h hAlloc sm vec oldData b ivs hpcm hrunm hspal h0m hclm
  dsimp only at hg
  rw [hlrm] at hg
  have hg' := SepWP.of_sameHooks (P := tchPC0.rebase tchPl0.base (fun _ => none))
    (Q := tchPC7.rebase tchPl7.base (fun _ => none))
    (by intro pc; rw [appendCore0_noHooks, appendGrow7_noHooks])
    rfl ((hclm 7 (by decide)).of_base_code rfl rfl) hg
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 516#64) hclm
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := emp)
    (SepWP.mono hg' (fun _ _ _ _ hp => hp) ?_) ?_)
  · simp only [emp_sepConj, sepConj_emp, hspm]
    rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart b ivs s0 sm hprocm hnsp.2.2.1]
    try simp only [List.length_map]
    exact Entails.refl _
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨appendGrowthOom_prefix appendCore0_noHooks rfl hsteps ho.1, ho.2⟩
  · intro sr Q hpcr hrunr hr
    rcases hr with ⟨hspr, hcsr, hlrr, hprocr, data, hac, hQ⟩
    apply SepWP.done hpcr hrunr
    intro hclr
    have hspral : sr.spAligned = true := by simpa only [State.spAligned, hspr] using hspal
    have h21r : sr.readReg64 .x21 = vec := by
      unfold CalleeSavedPreserved at hcsr
      exact hcsr.2.2.1.trans (h21m.trans hx21)
    have h23r : sr.readReg64 .x23 = s0.readReg64 .x0 := by
      unfold CalleeSavedPreserved at hcsr
      exact hcsr.2.2.2.2.1.trans h23m
    have ht := appendCore_grow_resume_preserved sr (s0.readReg64 .x0) vec hpcr hrunr hspral h21r h23r
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
      (F := appendRawVec vec data 4 0 ∗ tierCOwnedVec h data 8 8 0 4 [] ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart (mallocngAllocBudget true 32 b) ivs sm sr ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · simp only [emp_sepConj, sepConj_emp, hspm] at hQ ⊢
      exact hQ
    · intro sf Qf hpcf hrunf hf
      rcases hf with ⟨⟨hnst, htail⟩, hQf⟩
      have hprefix : sm.sp = s0.sp ∧ sm.readReg64 .x0 = vec ∧
          sm.readReg64 .lr = tchPl0.base + 516#64 ∧
          sm.readReg64 .x19 = s0.readReg64 .x19 ∧ sm.readReg64 .x20 = s0.readReg64 .x20 ∧
          sm.readReg64 .x21 = s0.readReg64 .x21 ∧ sm.readReg64 .x22 = s0.readReg64 .x22 ∧
          sm.readReg64 .x23 = s0.readReg64 .x0 ∧
          sm.readReg64 .x24 = s0.readReg64 .x24 ∧ sm.readReg64 .x25 = s0.readReg64 .x25 ∧
          sm.readReg64 .x26 = s0.readReg64 .x26 ∧ sm.readReg64 .x27 = s0.readReg64 .x27 ∧
          sm.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sm = calleeSavedVRegs s0 ∧
          MallocngProcPreserved s0 sm := by repeat' first | assumption | constructor
      have hstable := appendCore_grow_stable (s0.readReg64 .x0) vec rfl hx21 hprefix hspr hcsr hprocr htail
      refine ⟨hstable.1, hstable.2.1, hstable.2.2.1, hstable.2.2.2.1,
        hstable.2.2.2.2.1, hstable.2.2.2.2.2, data, ?_, ?_⟩
      · exact heapVecU8_callAccounting_prefix hprocm hnsp.2.1
          (heapVecU8_callAccounting_resume hac htail.2.2.2.2 hnst.2.1)
      · simp only [emp_sepConj] at hQf
        have he := heapVecU8_postEnv_resume h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart (mallocngAllocBudget true 32 b) ivs sm sr sf
          htail.2.2.2.2 hnst.2.2.1 hnst.2.1
        rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
          (mallocngAllocBudget true 32 b) ivs s0 sm sf hnsp.2.1] at he
        apply Entails.trans hQf
        apply sepConj_mono_right
        apply sepConj_mono_right
        apply sepConj_mono_right
        apply sepConj_mono_right
        exact sepConj_mono_left he


/-- Repeated core growth preserves every initialized value through the real
realloc call and restores the arguments required by the pending-value push. -/
theorem appendCore_grow_realloc [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (appendAllocatorHeapPlacement mpl)) (s0 : State) (vec oldData : BitVec 64)
    (capacity length : Nat) (payload : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^59) (hlen : payload.length = 8 * length)
    (hroom : length ≤ capacity) (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 524#64) s0
      (appendRawVec vec oldData capacity length ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        ⌜(MallocngInitBlock h.iface h.γ).pureWf oldData (8 * capacity, payload.map UInt8.toBitVec)⌝ ∗
        (h.iface.Block h.γ oldData (8 * capacity) ∗
        pointsToBytes oldData (payload.map UInt8.toBitVec) ∗
        memRegion (oldData + BitVec.ofNat 64 payload.length) (8 * capacity - payload.length)) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        appendChildReturnStable s0 sf ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = vec ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        ∃ data : BitVec 64,
          MallocngCallAccounting 16 (MallocngStepBound (8 * max (2 * capacity) 4 + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢ appendRawVec vec data (max (2 * capacity) 4) length ∗
            tierCOwnedVec h data 8 8 length (max (2 * capacity) 4) payload ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart (mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
                (8 * max (2 * capacity) 4) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜AppendGrowthOom tchMpl (8 * max (2 * capacity) 4 + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl7.base) hcl
  have hp := heapVecU8_sepPost_with_steps (appendCore_grow_call_preserved s0 vec hpc hrun hsp hx2)
  refine SepWP.bind_sepPost (SepWP.mono hp (fun _ _ _ _ hp => hp) (by wp_close_oom_default))
    (F := appendRawVec vec oldData capacity length ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      ⌜(MallocngInitBlock h.iface h.γ).pureWf oldData (8 * capacity, payload.map UInt8.toBitVec)⌝ ∗
      (h.iface.Block h.γ oldData (8 * capacity) ∗
        pointsToBytes oldData (payload.map UInt8.toBitVec) ∗
        memRegion (oldData + BitVec.ofNat 64 payload.length) (8 * capacity - payload.length)) ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hnsp, hregs⟩
  rcases hregs with ⟨hspm, h0m, hlrm, h19m, h20m, h21m, h22m, h23m,
    h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hg := append_grow_realloc_typed h hAlloc sm vec oldData capacity length payload b ivs hpos hcap hlen hroom hreq hpcm hrunm hspal h0m hclm
  dsimp only at hg
  rw [hlrm] at hg
  have hg' := SepWP.of_sameHooks (P := tchPC0.rebase tchPl0.base (fun _ => none))
    (Q := tchPC7.rebase tchPl7.base (fun _ => none))
    (by intro pc; rw [appendCore0_noHooks, appendGrow7_noHooks])
    rfl ((hclm 7 (by decide)).of_base_code rfl rfl) hg
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 516#64) hclm
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := emp)
    (SepWP.mono hg' (fun _ _ _ _ hp => hp) ?_) ?_)
  · simp only [emp_sepConj, sepConj_emp, hspm]
    rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart b ivs s0 sm hprocm hnsp.2.2.1]
    try simp only [List.length_map]
    exact Entails.refl _
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨appendGrowthOom_prefix appendCore0_noHooks rfl hsteps ho.1, ho.2⟩
  · intro sr Q hpcr hrunr hr
    rcases hr with ⟨hspr, hcsr, hlrr, hprocr, data, hac, hQ⟩
    apply SepWP.done hpcr hrunr
    intro hclr
    have hspral : sr.spAligned = true := by simpa only [State.spAligned, hspr] using hspal
    have h21r : sr.readReg64 .x21 = vec := by
      unfold CalleeSavedPreserved at hcsr
      exact hcsr.2.2.1.trans (h21m.trans hx21)
    have h23r : sr.readReg64 .x23 = s0.readReg64 .x0 := by
      unfold CalleeSavedPreserved at hcsr
      exact hcsr.2.2.2.2.1.trans h23m
    have ht := appendCore_grow_resume_preserved sr (s0.readReg64 .x0) vec hpcr hrunr hspral h21r h23r
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
      (F := appendRawVec vec data (max (2 * capacity) 4) length ∗
            tierCOwnedVec h data 8 8 length (max (2 * capacity) 4) payload ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart (mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
                (8 * max (2 * capacity) 4) b) ivs sm sr ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · simp only [emp_sepConj, sepConj_emp, hspm] at hQ ⊢
      exact hQ
    · intro sf Qf hpcf hrunf hf
      rcases hf with ⟨⟨hnst, htail⟩, hQf⟩
      have hprefix : sm.sp = s0.sp ∧ sm.readReg64 .x0 = vec ∧
          sm.readReg64 .lr = tchPl0.base + 516#64 ∧
          sm.readReg64 .x19 = s0.readReg64 .x19 ∧ sm.readReg64 .x20 = s0.readReg64 .x20 ∧
          sm.readReg64 .x21 = s0.readReg64 .x21 ∧ sm.readReg64 .x22 = s0.readReg64 .x22 ∧
          sm.readReg64 .x23 = s0.readReg64 .x0 ∧
          sm.readReg64 .x24 = s0.readReg64 .x24 ∧ sm.readReg64 .x25 = s0.readReg64 .x25 ∧
          sm.readReg64 .x26 = s0.readReg64 .x26 ∧ sm.readReg64 .x27 = s0.readReg64 .x27 ∧
          sm.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sm = calleeSavedVRegs s0 ∧
          MallocngProcPreserved s0 sm := by repeat' first | assumption | constructor
      have hstable := appendCore_grow_stable (s0.readReg64 .x0) vec rfl hx21 hprefix hspr hcsr hprocr htail
      refine ⟨hstable.1, hstable.2.1, hstable.2.2.1, hstable.2.2.2.1,
        hstable.2.2.2.2.1, hstable.2.2.2.2.2, data, ?_, ?_⟩
      · exact heapVecU8_callAccounting_prefix hprocm hnsp.2.1
          (heapVecU8_callAccounting_resume hac htail.2.2.2.2 hnst.2.1)
      · simp only [emp_sepConj] at hQf
        have he := heapVecU8_postEnv_resume h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart (mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
                (8 * max (2 * capacity) 4) b) ivs sm sr sf
          htail.2.2.2.2 hnst.2.2.1 hnst.2.1
        rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
          (mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
                (8 * max (2 * capacity) 4) b) ivs s0 sm sf hnsp.2.1] at he
        apply Entails.trans hQf
        apply sepConj_mono_right
        apply sepConj_mono_right
        apply sepConj_mono_right
        apply sepConj_mono_right
        exact sepConj_mono_left he

end CaseStudies.AlloyRlp.Proofs
