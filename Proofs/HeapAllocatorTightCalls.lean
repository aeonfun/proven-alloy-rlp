module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTight
import all VerifiedLibraries.Mallocng.Proofs.InternalPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- A concrete malloc call in the actual caller program, retaining the
tight normal accounting and OOM predicate. This is available from placement
alone, with the same environment and scratch ownership as the old call. -/
theorem heapAllocator_malloc_tight_call {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (γ : GhostName) (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = mpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)
    SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
            MallocngCallAccounting 16 (MallocngTightStepBound req.toNat b.peakCount) s0 sf⌝ ∗
          (J).Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngTightOomCond Syscall.standard req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := heapAllocator_malloc_tight_cross hp γ P hno hsvc
  refine SepWP.call_subroutine_frame hcall
    (x := (req, s0.sp, tp, brkStart, b, ivs)) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, hcl, hx0,
      SizeT, SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, hreq,
      decide_true, ↓reduceIte, OptOwn, sepConj_emp]
    apply SepWP.pure_elim
    rintro ⟨hpure, haccount⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, heapVecU8_allocator_return_stable hcsf haccount.1, ?_⟩
    apply Entails.pure_right ⟨hpure.2.1, hpure.2.2.1, hpure.2.2.2, haccount⟩
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, hreq] using hm

/-- Realloc with generic old-block ownership, the original initialized
prefix and the original request in the tight OOM condition. Normal mapping
accounting is deliberately identical to the reviewed realloc contract. -/
theorem heapAllocator_realloc_tight_call {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (γ : GhostName) (oldData req tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = mpl.base 52) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)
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
      (fun sf => ⌜MallocngTightOomCond Syscall.standard req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := heapAllocator_realloc_tight_cross hp γ P hno hsvc
  refine SepWP.call_subroutine_frame hcall
    (x := (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs)) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, mallocngReallocTightSpec, hcl, hx0, hx1,
      SizeT, SemType.valWf, OptOwn, CondOwn, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, mallocngReallocTightSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, mallocngReallocTightSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    change SepWP P _ sf
      ((allocatorReallocSpec J Syscall.standard γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 52)).post
        (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs) s0 sf ∗ emp) _ _
    simp only [sepConj_emp]
    rw [heapVecU8_realloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    apply SepWP.pure_elim
    rintro ⟨hpure, haccount⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, heapVecU8_allocator_return_stable hcsf haccount.1, ?_⟩
    apply Entails.pure_right ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2, haccount⟩
    simp only [Option.map_some, Option.getD_some]
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, mallocngReallocTightSpec, hreq] using hm

end CaseStudies.AlloyRlp.Proofs
