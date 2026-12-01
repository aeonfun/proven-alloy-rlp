module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import CaseStudies.AlloyRlp.Proofs.PayloadContract
public import ProofLib.SepLogic.WP.StepsProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem heapRecord_length (data capacity : Nat) (result : HeapResult) :
    (heapRecord data capacity result).length = 40 := by
  unfold heapRecord
  split <;> simp only [List.length_append, wordLE_length]

theorem heap_record_error (p : BitVec 64) (e : Nat) (he : e ≠ 0) :
    pointsToBytes p ((heapRecord 0 0 { error := e }).map UInt8.toBitVec) =
      (p ↦₆₄ 0#64) ∗ ((p + 8#64) ↦₆₄ 0#64) ∗
      ((p + 16#64) ↦₆₄ 0#64) ∗ ((p + 24#64) ↦₆₄ 0#64) ∗
      ((p + 32#64) ↦₆₄ BitVec.ofNat 64 e) := by
  simp only [heapRecord, he, ↓reduceIte, List.map_append, pointsToBytes_append,
    List.length_append, wordLE_bytes, ← pointsTo64_eq_pointsToBytes]
  ac_rfl

theorem heapBudgetPost_unchanged (h : HeapContext) (n : Nat) :
    HeapBudgetPost h n 0 h.budget := by
  simp [HeapBudgetPost, heapPeakCount, heapPeakCost, Nat.le_max_left]

theorem heap_noOrphan_of_perm {s0 sf : State} (ivs : List (BitVec 64 × Nat))
    (hp : sf.mem.perm = s0.mem.perm) :
    MallocngNoOrphanMappings ivs ivs s0.mem sf.mem := by
  intro a hm ha
  rcases ha with hu | hi
  · rw [hp] at hm
    rw [hm] at hu
    contradiction
  · exact hi

theorem heap_postEnv_of_unchanged (h : HeapContext) (mpl : Obj.MultiPlacement)
    {s0 sf : State} (htp : sf.tpidrEl0 = s0.tpidrEl0)
    (hbrk : sf.brk = s0.brk) (hstart : sf.brkStart = s0.brkStart)
    (hperm : sf.mem.perm = s0.mem.perm) :
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0 ⊢
      MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0 sf := by
  unfold MallocngPostEnv
  apply Entails.sepExists_right h.dynamicIvs
  apply Entails.pure_right (heap_noOrphan_of_perm h.dynamicIvs hperm)
  simp only [MallocngEnv, htp, hbrk, hstart]
  exact Entails.refl _

def heapErrorFrame (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (e : Nat) (s0 : State) : SepProp :=
  inputBytes m.input bytes ∗
    pointsToBytes m.output ((heapRecord 0 0 { error := e }).map UInt8.toBitVec) ∗
    memRegion (m.sp - 8192#64) 8192 ∗ heapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0

theorem heap_error_post (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (width e : Nat) (he : e ≠ 0)
    {s0 sf : State} (hret : sf.readReg64 .x0 = BitVec.ofNat 64 e)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    heapErrorFrame h mpl m bytes e s0 ⊢
      (heapCallSpec mpl h (decoderArgs bytes) bytes initial width { error := e }).post m s0 sf := by
  dsimp only [heapCallSpec, heapErrorFrame]
  refine Entails.sepExists_right (0#64) (Entails.sepExists_right 0
    (Entails.sepExists_right h.budget ?_))
  apply Entails.pure_right
    ⟨hret, by simp [heapMaxRequest], by simpa using heapBudgetPost_unchanged h bytes.length, hproc⟩
  dsimp only [heapOutput, heapScratchBytes]
  rw [ite_eq_left he]
  simp only [BitVec.reduceToNat, and_self, pure_true, sepConj_emp]
  have hen := heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hen)))

def heapPureErrorPost (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (e : Nat) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = BitVec.ofNat 64 e ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    (Q ⊢ heapErrorFrame h mpl m bytes e s0)

theorem heap_pure_error_lift (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (width e : Nat) (he : e ≠ 0)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (heapPureErrorPost h mpl m bytes e s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec mpl h (decoderArgs bytes) bytes initial width
          { error := e }).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  refine SepWP.mono (SepWP.lift_noSyscalls hno hwp hsvc) ?_
  intro sf Q _ _ ⟨hnsp, hret, hproc, hsp, hcs, hframe⟩
  refine ⟨?_, hsp, hcs⟩
  intro hm
  exact Satisfies.mono (sepConj_mono_left
    (Entails.trans hframe (heap_error_post h mpl m bytes initial width e he hret hproc
      hnsp.2.2.1 hnsp.2.1))) hm

theorem heap_record_empty (p : BitVec 64) (width consumed : Nat) :
    pointsToBytes p ((heapRecord width 0 { consumed := consumed }).map UInt8.toBitVec) =
      (p ↦₆₄ BitVec.ofNat 64 width) ∗ ((p + 8#64) ↦₆₄ 0#64) ∗
      ((p + 16#64) ↦₆₄ 0#64) ∗ ((p + 24#64) ↦₆₄ BitVec.ofNat 64 consumed) ∗
      ((p + 32#64) ↦₆₄ 0#64) := by
  simp only [heapRecord, ↓reduceIte, List.map_append, pointsToBytes_append,
    List.length_append, List.length_map, wordLE_length]
  simp only [wordLE_bytes, ← pointsTo64_eq_pointsToBytes, Nat.reduceAdd]
  ac_rfl

def heapEmptyFrame (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (width consumed : Nat) (s0 : State) : SepProp :=
  inputBytes m.input bytes ∗
    pointsToBytes m.output ((heapRecord width 0 { consumed := consumed }).map UInt8.toBitVec) ∗
    memRegion (m.sp - 8192#64) 8192 ∗ heapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0

theorem heap_empty_post (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (width consumed : Nat) (hw : 0 < width ∧ width < 2^64)
    {s0 sf : State} (hret : sf.readReg64 .x0 = 0#64)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    heapEmptyFrame h mpl m bytes width consumed s0 ⊢
      (heapCallSpec mpl h (decoderArgs bytes) bytes initial width { consumed := consumed }).post m s0 sf := by
  dsimp only [heapCallSpec, heapEmptyFrame]
  refine Entails.sepExists_right (BitVec.ofNat 64 width) (Entails.sepExists_right 0
    (Entails.sepExists_right h.budget ?_))
  apply Entails.pure_right
    ⟨hret, by simp [heapMaxRequest], by simpa using heapBudgetPost_unchanged h bytes.length, hproc⟩
  have hval : (BitVec.ofNat 64 width).toNat = width := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2]
  have hn : BitVec.ofNat 64 width ≠ 0#64 := by
    intro hz
    have := congrArg BitVec.toNat hz
    simp only [hval, BitVec.reduceToNat] at this
    omega
  simp only [heapOutput, heapScratchBytes, hval, Nat.mul_zero, List.length_nil,
    Nat.le_refl, ne_eq, hn, not_false_eq_true, not_true_eq_false, Nat.mod_self, Nat.add_zero,
    show width ≤ 2^64 by omega, iff_self, implies_true, and_self,
    pure_true, sepConj_emp, ↓reduceIte]
  have hen := heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hen)))

def heapPureEmptyPost (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (width consumed : Nat) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = 0#64 ∧ MallocngProcPreserved s0 sf ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    (Q ⊢ heapEmptyFrame h mpl m bytes width consumed s0)

theorem heap_pure_empty_lift (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (width consumed : Nat) (hw : 0 < width ∧ width < 2^64)
    {prog : Program} {s0 : State} {P R : SepProp}
    (hno : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) (s0.readReg64 .lr) s0 P
      (heapPureEmptyPost h mpl m bytes width consumed s0))
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog (s0.readReg64 .lr) s0 P (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec mpl h (decoderArgs bytes) bytes initial width
          { consumed := consumed }).post m s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  refine SepWP.mono (SepWP.lift_noSyscalls hno hwp hsvc) ?_
  intro sf Q _ _ ⟨hnsp, hret, hproc, hsp, hcs, hframe⟩
  refine ⟨?_, hsp, hcs⟩
  intro hm
  exact Satisfies.mono (sepConj_mono_left
    (Entails.trans hframe (heap_empty_post h mpl m bytes initial width consumed hw hret hproc
      hnsp.2.2.1 hnsp.2.1))) hm

end CaseStudies.AlloyRlp.Proofs
