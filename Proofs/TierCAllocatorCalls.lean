module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorTransport
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Invoke the real extracted malloc entry from the decoder, retaining its
terminal OOM predicate rather than postulating successful allocation. -/
theorem tierCAllocator_malloc_call [RlpTierCHeapPlaced] {J : MallocngIface}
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
      (fun sf => ⌜MallocngOomCond Syscall.standard req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := tierCAllocator_malloc_cross (mpl := nestedMpl) hAlloc RlpTierCHeapPlaced.placeable γ
    P
    hno hsvc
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
    apply SepWP.pure_elim
    rintro ⟨hpure, haccount⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, heapVecU8_allocator_return_stable hcsf haccount.1, ?_⟩
    apply Entails.pure_right ⟨hpure.1, hpure.2.1, hpure.2.2, haccount⟩
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hreq] using hm

/-- Invoke the real realloc entry on an owned partly initialized vector.
The old block is consumed, the initialized prefix survives, and terminal OOM
has exactly the reviewed allocator predicate, not an invented null return. -/
theorem tierCAllocator_realloc_call [RlpTierCHeapPlaced] {J : MallocngIface}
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
      (fun sf =>
        ⌜MallocngOomCond Syscall.standard (req.toNat + MaxAlignedAllocAlign)
          b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := tierCAllocator_realloc_cross (mpl := nestedMpl) hAlloc RlpTierCHeapPlaced.placeable γ
    P
    hno hsvc
  refine SepWP.call_subroutine_frame hcall
    (x := (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs)) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, hcl, hx0, hx1,
      SizeT, SemType.valWf, OptOwn, CondOwn, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, sepConj_emp]
    rw [heapVecU8_realloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    apply SepWP.pure_elim
    rintro ⟨hpure, haccount⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, heapVecU8_allocator_return_stable hcsf haccount.1, ?_⟩
    apply Entails.pure_right ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2, haccount⟩
    simp only [Option.map_some, Option.getD_some]
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, hreq] using hm

/-- Error cleanup can call the actual free entry without an allocation-success
or LR-preservation assumption. It recovers the released budget and has no OOM
outcome, exactly as the reviewed free specification states. -/
theorem tierCAllocator_free_call [RlpTierCHeapPlaced] {J : MallocngIface}
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (data tp brkStart : BitVec 64) (capacity : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP P (s0.readReg64 .lr) s0
      (⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
        (Q ⊢ ⌜MallocngCallAccounting 0 0 s0 sf⌝ ∗
          MallocngPostEnv J γ A tp brkStart
            (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := tierCAllocator_free_cross (mpl := nestedMpl) hAlloc RlpTierCHeapPlaced.placeable γ
    P
    hno hsvc
  refine SepWP.call_subroutine_frame hcall
    (x := (data, s0.sp, capacity, tp, brkStart, b, ivs)) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec, hcl, hx0,
      sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro haccount
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, heapVecU8_allocator_return_stable hcsf haccount.1,
      Entails.pure_right haccount (Entails.refl _)⟩
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec] at hm

end CaseStudies.AlloyRlp.Proofs
