module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocFundedResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Retain the actual malloc overhead index zero, exact roots and next environment.
This stronger internal ownership comes from real enframe execution; it is
needed to justify tight effective requests in later vector reallocations. -/
theorem tierCAllocatorMallocSuccessRoots_tightEnv [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (req : Nat) (s0 sf : State) (roots : List (BitVec 64 × Nat)) :
    tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req s0 sf roots ⊢
      ∃∗ bs : List (BitVec 8),
        ⌜MallocngBlockWf (sf.readReg64 .x0) req ∧ bs.length = req ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
        stackFrame s0 704 ∗ MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗
        ((sf.readReg64 .x0) ↦ₛ bs) ∗
        MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngAllocBudget true req b) roots sf := by
  unfold tierCAllocatorMallocSuccessRoots
  dsimp only
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_elim
  intro p
  apply Entails.sepExists_elim
  intro bs
  apply Entails.sepExists_elim
  intro after
  rw [sepConj_comm (stackFrame s0 704) _]
  simp only [sepConj_assoc]
  apply Entails.pure_left
  rintro ⟨h0, htp, hbrk, hWf, hLen, hNo, hi, hRoots, _⟩
  subst p
  subst roots
  apply Entails.sepExists_right bs
  apply Entails.pure_right ⟨hWf, hLen, hNo⟩
  have hEnv : (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk
        (mallocngAllocBudget true req b).liveCost (mallocngAllocBudget true req b).peakCost after ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ⊢
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true req b) (dynamicRootRegions after) sf := by
    unfold MallocngEnv
    apply Entails.pure_right ⟨htp, hbrk⟩
    change _ ⊢ MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart sf.brk (mallocngAllocBudget true req b) _
    rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Entails.sepExists_right after
    rw [propext ⟨fun _ => trivial, fun _ => hi⟩, pure_true, emp_sepConj]
    sep_entail
  apply Entails.trans (Q :=
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk
        (mallocngAllocBudget true req b).liveCost (mallocngAllocBudget true req b).peakCost after ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ∗
    MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗ ((sf.readReg64 .x0) ↦ₛ bs) ∗ stackFrame s0 704)
    (by sep_entail)
  apply Entails.trans (sepConj_mono_left hEnv)
  sep_entail

/-- Complete funded real malloc call in any actual caller program with the
standard syscall handler. Original caller resources supply the concrete
model; the initialized bytes, zero-overhead block token, exact next environment,
full1024byte caller scratch, ABI and physical reserve are returned.
Global physical/RW/mapping invariants index the exact returned environment.
No allocator, model, success or recursive-body premise is used. -/
theorem tierCAllocatorVm_malloc_funded_tight_resources [RlpTierCHeapPlaced]
    (P : Program) (hNoHooks : ∀ pc, P.externAt? pc = none) (hSvc : P.svc = Syscall.standard)
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hpc : s0.pc = tierCStockMallocPl22.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP P
      (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ ∃∗ bs : List (BitVec 8),
          ⌜MallocngBlockWf (sf.readReg64 .x0) req ∧ bs.length = req ∧
            MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
          MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗ ((sf.readReg64 .x0) ↦ₛ bs) ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
            (mallocngAllocBudget true req b) roots sf ∗ stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  have hStack : stackFrameAt s0.sp mallocngStackBytes =
      stackFrame s0 704 ∗ memRegion (s0.sp - 1024#64) 320 := by
    rw [stackFrameAt_eq_memRegion s0.sp mallocngStackBytes (by decide)]
    simp only [mallocngStackBytes, stackFrame]
    rw [memRegion_split (s0.sp - 1024#64) 320 704 (by decide)]
    rw [show s0.sp - 1024#64 + 320#64 = s0.sp - 704#64 by bv_omega]
    exact sepConj_comm _ _
  have hRun := tierCAllocatorVm_malloc_env_resources h n sInit s0 γ tp brkStart b ivs req hreq hx0
    hpc hrun hal hcl hf hcost hcount hconserve hcover hmapped
  have hCall := SepWP.of_sameHooks (P := P)
    (Q := tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
    (by intro pc; simp only [tierCStockMallocPC22, PlacedLib.externAt?_program_rebase_none, hNoHooks pc])
    hSvc.symm ((hcl 22 (by decide)).of_base_code rfl rfl) hRun
  refine SepWP.weaken_pre (by rw [hStack]; sep_entail)
    (SepWP.mono (heapVecU8_frame hCall (F := memRegion (s0.sp - 1024#64) 320)) ?_)
  rintro sf Q _ _ ⟨Q0, ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hBody⟩, hQ⟩
  refine ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, Entails.trans hQ ?_⟩
  apply Entails.trans (sepConj_mono_left (Entails.trans hBody
    (tierCAllocatorMallocSuccessRoots_tightEnv γ tp brkStart b ivs req s0 sf roots)))
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro bs
  simp only [sepConj_assoc]
  apply Entails.pure_left
  intro hPure
  apply Entails.sepExists_right bs
  apply Entails.pure_right hPure
  rw [hStack]
  sep_entail


/-- The concrete zero-overhead token supplies the tight sixteen-byte-aligned
ownership required by realloc; the bound comes from actual malloc execution. -/
theorem tierCMalloc_tokenK0_tight (γ : GhostName) (p : BitVec 64) (req : Nat) :
    MallocngBlockTokenK γ p req 0 ⊢ MallocngTightBlock γ p req 16 := by
  apply Entails.sepExists_right 0
  apply Entails.pure_right (show 0 ≤ 16 - 16 by decide)
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
