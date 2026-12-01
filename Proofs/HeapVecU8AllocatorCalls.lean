module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

/-! Allocator calls in the decoder's actual program.

These contracts consume only `hAlloc`, discharging restricted loading and transporting
the stock program before switching to the caller's program. They retain the exact
upstream argument types, ownership, budget transitions and abnormal outcomes.

The address record remains the sparse stock record. In particular, these lemmas do
not silently identify an arbitrary interface's heap at two different nominal bases.
-/

theorem heapVecU8_malloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorMallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 44))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 44) (by decide)
    ((heapExtractedAllocatorContract_of_allocatorContract hAlloc γ).1) hno hsvc

theorem heapVecU8_realloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorReallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 52))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 52) (by decide)
    ((heapExtractedAllocatorContract_of_allocatorContract hAlloc γ).2.1) hno hsvc

theorem heapVecU8_free_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P (mpl.base 43)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 43))) :=
  MultiPlacedLib.subroutine_ok_of_block (j := 43) (by decide)
    ((heapExtractedAllocatorContract_of_allocatorContract hAlloc γ).2.2) hno hsvc

/-- The normal malloc post owns every byte of the requested block, not merely
a non-null return register. No conclusion about terminal OOM is dropped. -/
theorem heapVecU8_malloc_post (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (base req sp tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sf : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize) :
    (allocatorMallocSpec J svc γ A base).post (req, sp, tp, brkStart, b, ivs) s0 sf =
      ⌜(sf.readReg64 .x0 ≠ 0#64 ∧
          16 ∣ (sf.readReg64 .x0).toNat ∧
          (sf.readReg64 .x0).toNat + req.toNat < 2^64) ∧
        MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
      (J.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat) ∗
      MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
      stackFrameAt sp mallocngStackBytes := by
  simp [allocatorMallocSpec, hreq, OptOwn]

/-- Reallocation consumes the old token and returns the entire initialized
prefix plus the new spare region. Its OOM request still includes the upstream
alignment allowance; this lemma does not tighten it by assumption. -/
theorem heapVecU8_realloc_post (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (base oldData req sp tp brkStart : BitVec 64)
    (oldBlk : Option (Nat × List (BitVec 8))) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sf : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize) :
    let kept := ((oldBlk.map Prod.snd).getD []).take req.toNat
    (allocatorReallocSpec J svc γ A base).post
        (oldData, req, sp, oldBlk, tp, brkStart, b, ivs) s0 sf =
      ⌜(sf.readReg64 .x0 ≠ 0#64 ∧
          16 ∣ (sf.readReg64 .x0).toNat ∧
          (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat) ∧
        MallocngCallAccounting 16
          (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf⌝ ∗
      (J.Block γ (sf.readReg64 .x0) req.toNat ∗
        pointsToBytes (sf.readReg64 .x0) kept ∗
        memRegion (sf.readReg64 .x0 + BitVec.ofNat 64 kept.length)
          (req.toNat - kept.length)) ∗
      MallocngPostEnv J γ A tp brkStart
        (mallocngReallocBudget true oldBlk req.toNat b) ivs s0 sf ∗
      stackFrameAt sp mallocngStackBytes := by
  simp [allocatorReallocSpec, hreq, OptOwn, CondOwn]

/-- Both actual allocator return specifications provide precisely the stable
register subset the growth epilogues use. LR is intentionally not included:
it is caller-saved and is not promised by `subroutine_ok` or `hAlloc`. -/
theorem heapVecU8_allocator_return_stable {s0 sf : State}
    (hcs : CalleeSavedPreserved s0 sf)
    (hp : MallocngProcPreserved s0 sf) :
    heapU8GrowStable s0 sf :=
  heapU8GrowStable_of_calleeSaved hcs hp

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Invoke the real extracted malloc entry from the decoder, retaining its
terminal OOM predicate rather than postulating successful allocation. -/
theorem heapVecU8_malloc_call [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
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
  have hcall := heapVecU8_malloc_cross hAlloc γ
    (heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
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
theorem heapVecU8_realloc_call [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (oldData req tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 52) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let kept := oldBs.take req.toNat
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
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
  have hcall := heapVecU8_realloc_cross hAlloc γ
    (heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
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
theorem heapVecU8_free_call [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (data tp brkStart : BitVec 64) (capacity : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hpc : s0.pc = heapMpl.base 43) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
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
  have hcall := heapVecU8_free_cross hAlloc γ
    (heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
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
