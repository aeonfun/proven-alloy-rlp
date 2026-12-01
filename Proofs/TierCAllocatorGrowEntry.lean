module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AllocatorResume
public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorResume
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorEntryTrace

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Real stock call through the original finish-grow return, with current entry resources retained on OOM. -/
theorem tierCVecU64_malloc_finish_return_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = nestedPl8.base + 200#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC8.rebase nestedPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (J.Block γ data req.toNat ∗ memRegion data req.toNat) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        none req.toNat s0 sf⌝) := by
  dsimp only
  have hcall := tierCVecU64_malloc_finish_return hAlloc γ entry s0 out req tp brkStart b ivs
    hreq hpc hrun hsp hx0 hx19 hx20 hlr hstable hcl
  dsimp only at hcall
  have hremember := tierCAllocator_capture_oom_entry
    (entry := TierCAllocatorEntryOwned J γ tp brkStart b ivs none s0)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (fun R hm => ⟨memRegion out 24 ∗ heapU64FinishSaved s0.sp entry ∗ R, by
      apply Satisfies.of_entails hm
      dsimp only
      try simp only [emp_sepConj]
      sep_entail⟩) hcall
  refine SepWP.mono hremember (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  rcases hm.1 with ⟨hown, hsteps, hf, ho⟩
  refine ⟨⟨s0, Steps.refl s0, hrun, hsp, hcl, ?_, hown, hsteps, hf, ho⟩, hm.2⟩
  exact ⟨hpc, by rw [hx0]⟩

/-- Real stock call through the original finish-grow return, with current entry resources retained on OOM. -/
theorem tierCVecU64_realloc_finish_return_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = nestedPl8.base + 176#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let kept := oldBs.take req.toNat
    SepWP (nestedPC8.rebase nestedPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat ∧
          MallocngCallAccounting 16
            (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (MallocngInitBlock J γ).interp data (req.toNat, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, capacity, oldBs)) (req.toNat + MaxAlignedAllocAlign) s0 sf⌝) := by
  dsimp only
  have hcall := tierCVecU64_realloc_finish_return hAlloc γ entry s0 out oldData req tp brkStart capacity oldBs b ivs
    hreq hpc hrun hsp hx0 hx1 hx19 hx20 hlr hstable hcl
  dsimp only at hcall
  have hremember := tierCAllocator_capture_oom_entry
    (entry := TierCAllocatorEntryOwned J γ tp brkStart b ivs (some (oldData, capacity, oldBs)) s0)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (fun R hm => ⟨memRegion out 24 ∗ heapU64FinishSaved s0.sp entry ∗ R, by
      apply Satisfies.of_entails hm
      dsimp only
      try simp only [emp_sepConj]
      sep_entail⟩) hcall
  refine SepWP.mono hremember (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  rcases hm.1 with ⟨hown, hsteps, hf, ho⟩
  refine ⟨⟨s0, Steps.refl s0, hrun, hsp, hcl, ?_, hown, hsteps, hf, ho⟩, hm.2⟩
  exact ⟨hpc, hx0, by rw [hx1]⟩

/-- Real stock call through the original finish-grow return, with current entry resources retained on OOM. -/
theorem nestedOuter_malloc_finish_return_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = nestedPl46.base + 120#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (J.Block γ data req.toNat ∗ memRegion data req.toNat) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        none req.toNat s0 sf⌝) := by
  dsimp only
  have hcall := nestedOuter_malloc_finish_return hAlloc γ entry s0 out req tp brkStart b ivs
    hreq hpc hrun hsp hx0 hx19 hx20 hlr hstable hcl
  dsimp only at hcall
  have hremember := tierCAllocator_capture_oom_entry
    (entry := TierCAllocatorEntryOwned J γ tp brkStart b ivs none s0)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (fun R hm => ⟨memRegion out 24 ∗ heapU64FinishSaved s0.sp entry ∗ R, by
      apply Satisfies.of_entails hm
      dsimp only
      try simp only [emp_sepConj]
      sep_entail⟩) hcall
  refine SepWP.mono hremember (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  rcases hm.1 with ⟨hown, hsteps, hf, ho⟩
  refine ⟨⟨s0, Steps.refl s0, hrun, hsp, hcl, ?_, hown, hsteps, hf, ho⟩, hm.2⟩
  exact ⟨hpc, by rw [hx0]⟩

/-- Real stock call through the original finish-grow return, with current entry resources retained on OOM. -/
theorem nestedOuter_realloc_finish_return_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = nestedPl46.base + 92#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let kept := oldBs.take req.toNat
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat ∧
          MallocngCallAccounting 16
            (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (MallocngInitBlock J γ).interp data (req.toNat, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, capacity, oldBs)) (req.toNat + MaxAlignedAllocAlign) s0 sf⌝) := by
  dsimp only
  have hcall := nestedOuter_realloc_finish_return hAlloc γ entry s0 out oldData req tp brkStart capacity oldBs b ivs
    hreq hpc hrun hsp hx0 hx1 hx19 hx20 hlr hstable hcl
  dsimp only at hcall
  have hremember := tierCAllocator_capture_oom_entry
    (entry := TierCAllocatorEntryOwned J γ tp brkStart b ivs (some (oldData, capacity, oldBs)) s0)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (fun R hm => ⟨memRegion out 24 ∗ heapU64FinishSaved s0.sp entry ∗ R, by
      apply Satisfies.of_entails hm
      dsimp only
      try simp only [emp_sepConj]
      sep_entail⟩) hcall
  refine SepWP.mono hremember (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  rcases hm.1 with ⟨hown, hsteps, hf, ho⟩
  refine ⟨⟨s0, Steps.refl s0, hrun, hsp, hcl, ?_, hown, hsteps, hf, ho⟩, hm.2⟩
  exact ⟨hpc, hx0, by rw [hx1]⟩

end CaseStudies.AlloyRlp.Proofs
