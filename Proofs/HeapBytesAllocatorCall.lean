module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real stock malloc contract in the Bytes decoder's own program. Its
only semantic premise is the reviewed allocator bundle, and its genuine
terminal OOM branch is retained. -/
theorem heapBytes_malloc_call [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (s0.readReg64 .lr) s0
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
    (heapPC9.rebase heapPl9.base (fun _ => none))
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


end CaseStudies.AlloyRlp.Proofs
