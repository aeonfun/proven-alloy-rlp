module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorEntryTrace

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Real stock malloc with entry ownership and the actual terminal suffix retained.
The normal post and the sole allocator premise are unchanged. -/
theorem tierCAllocator_malloc_call_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
            MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
          J.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        none req.toNat s0 sf⌝) := by
  dsimp only
  have hcall := tierCAllocator_malloc_call P hno hsvc hAlloc γ req tp brkStart b ivs s0
    hreq hpc hrun hsp hx0 hcl
  dsimp only at hcall
  have hremember := tierCAllocator_capture_oom_entry
    (entry := TierCAllocatorEntryOwned J γ tp brkStart b ivs none s0)
    hno hsvc (fun R hm => ⟨R, by
      simpa only [TierCAllocatorEntryOwned, emp_sepConj, sepConj_assoc] using hm⟩) hcall
  refine SepWP.mono hremember (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  rcases hm.1 with ⟨hown, hsteps, hf, ho⟩
  refine ⟨⟨s0, Steps.refl s0, hrun, hsp, hcl, ?_, hown, hsteps, hf, ho⟩, hm.2⟩
  exact ⟨hpc, by rw [hx0]⟩

/-- Real stock realloc with entry ownership and the actual terminal suffix retained.
The normal post and the sole allocator premise are unchanged. -/
theorem tierCAllocator_realloc_call_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (oldData req tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let kept := oldBs.take req.toNat
    SepWP P (s0.readReg64 .lr) s0
      (⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat ∧
            MallocngCallAccounting 16
              (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf⌝ ∗
          (MallocngInitBlock J γ).interp (sf.readReg64 .x0) (req.toNat, kept) ∗
          MallocngPostEnv J γ A tp brkStart
            (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, capacity, oldBs)) (req.toNat + MaxAlignedAllocAlign) s0 sf⌝) := by
  dsimp only
  have hcall := tierCAllocator_realloc_call P hno hsvc hAlloc γ oldData req tp brkStart capacity oldBs b ivs s0
    hreq hpc hrun hsp hx0 hx1 hcl
  dsimp only at hcall
  have hremember := tierCAllocator_capture_oom_entry
    (entry := TierCAllocatorEntryOwned J γ tp brkStart b ivs (some (oldData, capacity, oldBs)) s0)
    hno hsvc (fun R hm => ⟨R, by
      simpa only [TierCAllocatorEntryOwned, emp_sepConj, sepConj_assoc] using hm⟩) hcall
  refine SepWP.mono hremember (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  rcases hm.1 with ⟨hown, hsteps, hf, ho⟩
  refine ⟨⟨s0, Steps.refl s0, hrun, hsp, hcl, ?_, hown, hsteps, hf, ho⟩, hm.2⟩
  exact ⟨hpc, hx0, by rw [hx1]⟩

end CaseStudies.AlloyRlp.Proofs
