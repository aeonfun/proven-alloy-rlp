module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- An abbreviation for the existing reviewed nested-decoder target. -/
def nestedHeapSpec (mpl : MultiPlacement) (h : HeapContext)
    (bytes initial : List UInt8) (result : NestedResult) : Spec CallMemory :=
  tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
    (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
    (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
    (fun m budget => inputBytes m.input bytes ∗
      tierCNestedOutput h bytes.length m.output result budget) result.error
    (fun h _ => TierCNestedDecodeCallResourcesFit h bytes)

theorem tierCHeapBudgetPost_unchanged (h : HeapContext) (n : Nat) :
    TierCHeapBudgetPost h n [] [] h.budget := by
  simp [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, tierCPeakCount,
    tierCPeakCost, tierCAddedCount, tierCMaxRequest, Nat.le_max_left]

def nestedErrorFrame (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (e : Nat) (s0 : State) : SepProp :=
  inputBytes m.input bytes ∗
    pointsToBytes m.output ((heapRecord 0 0 { error := e }).map UInt8.toBitVec) ∗
    memRegion (m.sp - 8192#64) 8192 ∗ tierCHeapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0

theorem nested_error_post (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (e : Nat) (he : e ≠ 0)
    {s0 sf : State} (hret : sf.readReg64 .x0 = BitVec.ofNat 64 e)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    nestedErrorFrame h mpl m bytes e s0 ⊢
      (nestedHeapSpec mpl h bytes initial { error := e }).post m s0 sf := by
  dsimp only [nestedHeapSpec, tierCHeapCallSpec, nestedErrorFrame]
  refine Entails.sepExists_right h.budget ?_
  apply Entails.pure_right ⟨hret, hproc⟩
  dsimp only [tierCNestedOutput]
  rw [ite_eq_left he]
  simp only [heapScratchBytes]
  have hen := heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm
  have hb := tierCHeapBudgetPost_unchanged h bytes.length
  apply Entails.trans (Q := inputBytes m.input bytes ∗
    pointsToBytes m.output ((heapRecord 0 0 { error := e }).map UInt8.toBitVec) ∗
    memRegion (m.sp - 8192#64) 8192 ∗ tierCHeapLibraryData mpl ∗
    MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0 sf)
  · exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right hen)))
  · apply Entails.trans (Entails.pure_right hb (Entails.refl _))
    sep_entail

def nestedPureErrorPost (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (e : Nat) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = BitVec.ofNat 64 e ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    (Q ⊢ nestedErrorFrame h mpl m bytes e s0)

theorem nested_pure_error_lift (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (e : Nat) (he : e ≠ 0)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (nestedPureErrorPost h mpl m bytes e s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (nestedHeapSpec mpl h bytes initial { error := e }).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  refine SepWP.mono (SepWP.lift_noSyscalls hno hwp hsvc) ?_
  intro sf Q _ _ ⟨hnsp, hret, hproc, hsp, hcs, hframe⟩
  refine ⟨?_, hsp, hcs⟩
  intro hm
  exact Satisfies.mono (sepConj_mono_left
    (Entails.trans hframe (nested_error_post h mpl m bytes initial e he hret hproc
      hnsp.2.2.1 hnsp.2.1))) hm

theorem tierCHeapBudgetPost_zero (h : HeapContext) (n : Nat) :
    TierCHeapBudgetPost h n [] [0] h.budget := by
  simp [TierCHeapBudgetPost, tierCBlockCount, tierCBlockCost, tierCPeakCount,
    tierCPeakCost, tierCAddedCount, tierCMaxRequest, Nat.le_max_left]

def nestedEmptyFrame (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (consumed : Nat) (s0 : State) : SepProp :=
  inputBytes m.input bytes ∗
    pointsToBytes m.output ((heapRecord 8 0 { consumed := consumed }).map UInt8.toBitVec) ∗
    memRegion (m.sp - 8192#64) 8192 ∗ tierCHeapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0

theorem nested_empty_output (h : HeapContext) (n : Nat) (out : BitVec 64) (consumed : Nat) :
    pointsToBytes out ((heapRecord 8 0 { consumed := consumed }).map UInt8.toBitVec) ⊢
      tierCNestedOutput h n out { consumed := consumed } h.budget := by
  dsimp only [tierCNestedOutput]
  refine Entails.sepExists_right (8#64) (Entails.sepExists_right 0
    (Entails.sepExists_right ([] : List TierCAllocation) ?_))
  simpa [tierCNestedRecords, tierCOwnedVec, tierCVecStorage, TierCFreshVecShape,
    tierCVecCapacity, sepAll, tierCHeapBudgetPost_zero] using
    (Entails.refl (pointsToBytes out
      ((heapRecord 8 0 { consumed := consumed }).map UInt8.toBitVec)))

theorem nested_empty_post (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (consumed : Nat)
    {s0 sf : State} (hret : sf.readReg64 .x0 = 0#64)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    nestedEmptyFrame h mpl m bytes consumed s0 ⊢
      (nestedHeapSpec mpl h bytes initial { consumed := consumed }).post m s0 sf := by
  dsimp only [nestedHeapSpec, tierCHeapCallSpec, nestedEmptyFrame]
  refine Entails.sepExists_right h.budget ?_
  apply Entails.pure_right ⟨hret, hproc⟩
  have hen := heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm
  apply Entails.trans (sepConj_mono_right (sepConj_mono
    (nested_empty_output h bytes.length m.output consumed)
    (sepConj_mono_right (sepConj_mono_right hen))))
  simp only [heapScratchBytes]
  sep_entail

def nestedPureEmptyPost (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (consumed : Nat) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = 0#64 ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    (Q ⊢ nestedEmptyFrame h mpl m bytes consumed s0)

theorem nested_pure_empty_lift (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (consumed : Nat)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (nestedPureEmptyPost h mpl m bytes consumed s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (nestedHeapSpec mpl h bytes initial { consumed := consumed }).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  refine SepWP.mono (SepWP.lift_noSyscalls hno hwp hsvc) ?_
  intro sf Q _ _ ⟨hnsp, hret, hproc, hsp, hcs, hframe⟩
  refine ⟨?_, hsp, hcs⟩
  intro hm
  exact Satisfies.mono (sepConj_mono_left
    (Entails.trans hframe (nested_empty_post h mpl m bytes initial consumed hret hproc
      hnsp.2.2.1 hnsp.2.1))) hm

end CaseStudies.AlloyRlp.Proofs
