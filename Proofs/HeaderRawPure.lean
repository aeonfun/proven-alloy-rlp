module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawModel
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Abbreviation of the reviewed contract, with no added outcomes or premises. -/
abbrev rawSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (bytes initial : List UInt8) (r : RawResult) : Spec CallMemory :=
  tierCHeapCallSpec mpl h bytes.length 56 (decoderArgs bytes)
    (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
    (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
    (fun m budget => inputBytes m.input bytes ∗
      tierCRawOutput h bytes.length m.output r budget) r.error
    (fun h _ => TierCRawResourcesFit h r.spans.length)

def rawFrame (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (r : RawResult) (s0 : State) : SepProp :=
  (inputBytes m.input bytes ∗ tierCRawOutput h bytes.length m.output r h.budget) ∗
    memRegion (m.sp - 8192#64) 8192 ∗ tierCHeapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0

theorem raw_post (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (r : RawResult)
    {s0 sf : State} (hret : sf.readReg64 .x0 = BitVec.ofNat 64 r.error)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    rawFrame h mpl m bytes r s0 ⊢ (rawSpec mpl h bytes initial r).post m s0 sf := by
  dsimp only [rawSpec, tierCHeapCallSpec, rawFrame]
  apply Entails.sepExists_right h.budget
  apply Entails.pure_right ⟨hret, hproc⟩
  have hen := heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hen))

def rawPurePost (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (r : RawResult) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = BitVec.ofNat 64 r.error ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ rawFrame h mpl m bytes r s0)

/-- Transfer a proved execution of the real instructions without syscalls to
the unchanged reviewed heap postcondition, retaining arbitrary caller frames. -/
theorem raw_pure_lift (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (r : RawResult)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (rawPurePost h mpl m bytes r s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R → sf.mem ⊨ (rawSpec mpl h bytes initial r).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  refine SepWP.mono (SepWP.lift_noSyscalls hno hwp hsvc) ?_
  intro sf Q _ _ ⟨hnsp, hret, hproc, hsp, hcs, hframe⟩
  refine ⟨?_, hsp, hcs⟩
  intro hm
  exact Satisfies.mono (sepConj_mono_left
    (Entails.trans hframe (raw_post h mpl m bytes initial r hret hproc
      hnsp.2.2.1 hnsp.2.1))) hm

theorem raw_output_noalloc (h : HeapContext) (n : Nat) (p : BitVec 64) (r : RawResult)
    (hr : r.error ≠ 0 ∨ r.kind = 0) :
    tierCRawOutput h n p r h.budget =
      pointsToBytes p ((rawRecord 0 0 r).map UInt8.toBitVec) := by
  simp only [tierCRawOutput, hr, ↓reduceIte, budget_unchanged, pure_true, sepConj_emp]

theorem raw_output_kind_zero (h : HeapContext) (n : Nat) (p : BitVec 64)
    (offset length : Nat) (spans : List (Nat × Nat)) (consumed error : Nat) :
    tierCRawOutput h n p ⟨0, offset, length, spans, consumed, error⟩ h.budget =
      pointsToBytes p ((rawRecord 0 0 ⟨0, offset, length, spans, consumed, error⟩).map UInt8.toBitVec) :=
  raw_output_noalloc h n p _ (Or.inr rfl)

def rawRecordPurePost (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (r : RawResult) (data capacity : Nat)
    (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = BitVec.ofNat 64 r.error ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    (Q ⊢ (inputBytes m.input bytes ∗
      pointsToBytes m.output ((rawRecord data capacity r).map UInt8.toBitVec)) ∗
      memRegion (m.sp - 8192#64) 8192 ∗ tierCHeapLibraryData mpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart h.budget h.dynamicIvs s0)

theorem raw_pure_record_lift (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (r : RawResult) (data capacity : Nat)
    (hout : pointsToBytes m.output ((rawRecord data capacity r).map UInt8.toBitVec) ⊢
      tierCRawOutput h bytes.length m.output r h.budget)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (rawRecordPurePost h mpl m bytes r data capacity s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R → sf.mem ⊨ (rawSpec mpl h bytes initial r).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  apply raw_pure_lift h mpl m bytes initial r hno (hsvc := hsvc)
  refine SepWP.mono hwp ?_
  intro sf Q _ _ ⟨hret, hproc, hsp, hcs, hframe⟩
  refine ⟨hret, hproc, hsp, hcs, Entails.trans hframe ?_⟩
  exact sepConj_mono_left (sepConj_mono_right hout)

theorem raw_output_emptyList (h : HeapContext) (n : Nat) (p : BitVec 64) (consumed : Nat) :
    pointsToBytes p ((rawRecord 8 0 { kind := 1, consumed }).map UInt8.toBitVec) ⊢
      tierCRawOutput h n p { kind := 1, consumed } h.budget := by
  simp only [tierCRawOutput, Nat.reduceEqDiff, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  apply Entails.sepExists_right (8#64)
  apply Entails.sepExists_right 0
  simp only [tierCOwnedVec, rawSpanBytes, List.map_nil, List.flatten_nil,
    List.length_nil, Nat.mul_zero, tierCVecStorage, ↓reduceIte, TierCFreshVecShape]
  simp only [budget_zero, BitVec.reduceToNat, BitVec.reduceEq, Nat.reduceMod,
    Nat.reducePow, Nat.reduceLT, Nat.reduceLeDiff, Nat.add_zero,
    Nat.le_refl, implies_true, and_self, true_and, ne_eq,
    not_false_eq_true, pure_true, sepConj_emp]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
