module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrow
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

theorem append_allocator_return_stable {s0 sf : State}
    (hcs : CalleeSavedPreserved s0 sf) (hp : MallocngProcPreserved s0 sf) :
    appendGrowStable s0 sf := by
  unfold CalleeSavedPreserved appendGrowStable MallocngProcPreserved at *
  simp_all

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual loaded Tier C image permits the same allocator call in any
hook-free block context with the real supervisor. Code loading comes from the
call specification itself; no caller-side allocator axiom is introduced. -/
theorem append_subroutine_in_context {α : Type} [RlpTierCHeapPlaced]
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    {addr : BitVec 64} {spec : Spec α}
    (hc : subroutine_ok (tchPC0.rebase tchPl0.base (fun _ => none)) addr
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl spec)) :
    subroutine_ok P addr (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl spec) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hp : s0.mem ⊨ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗ (spec.pre x s0 ∗ R) := by
    have heq : (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl spec).pre x s0 ∗ R =
        ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗ (spec.pre x s0 ∗ R) := by
      dsimp only [MultiPlacedLib.withCodeLoaded]
      ac_rfl
    exact heq ▸ hpre
  rw [satisfies_pure_sepConj] at hp
  have hcl0 : (tchPC0.rebase tchPl0.base (fun _ => none)).CodeLoaded s0.mem :=
    (hp.1 0 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hc x R s0 hpc hrun hpre hsp hcl0
  exact ⟨sf, Steps.of_sameHooks
    (by intro pc; rw [hno]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    hsvc.symm hs, hout⟩

/- Typed actual allocator invocations at the Tier C addresses. Every original
ownership, accounting and terminal-OOM clause is retained; no allocation
success or stronger physical reserve is assumed. -/
theorem append_malloc_invoke [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (appendAllocatorHeapPlacement mpl)) (γ : GhostName)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ appendGrowStable s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
            MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
          J.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := append_subroutine_in_context P hno hsvc (appendAllocator_malloc_ok hAlloc γ)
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
    refine ⟨hspf, hcsf, append_allocator_return_stable hcsf haccount.1, ?_⟩
    apply Entails.pure_right ⟨hpure.1, hpure.2.1, hpure.2.2, haccount⟩
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorMallocSpec, hreq] using hm

theorem append_realloc_invoke [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (appendAllocatorHeapPlacement mpl)) (γ : GhostName)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (oldData req tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    let kept := oldBs.take req.toNat
    SepWP P (s0.readReg64 .lr) s0
      (⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ appendGrowStable s0 sf ∧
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
  have hcall := append_subroutine_in_context P hno hsvc (appendAllocator_realloc_ok hAlloc γ)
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
    refine ⟨hspf, hcsf, append_allocator_return_stable hcsf haccount.1, ?_⟩
    apply Entails.pure_right ⟨hpure.1, hpure.2.1, hpure.2.2.1, hpure.2.2.2, haccount⟩
    simp only [Option.map_some, Option.getD_some]
    sep_entail
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, hreq] using hm


end CaseStudies.AlloyRlp.Proofs
