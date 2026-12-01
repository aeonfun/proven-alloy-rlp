module

public import CaseStudies.AlloyRlp.Proofs.TierBMallocOom
import all VerifiedLibraries.Mallocng.Proofs.InternalPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Preserve an actual caller prefix while changing only its block view. -/
theorem tierBVector_prefix_steps {P : Program} {mpl : MultiPlacement} {s0 sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = appendWritableSvc)
    (he : Steps P s0 sf) :
    Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sf := by
  apply Steps.of_sameHooks (Q := P) _ hs he
  intro pc
  rw [hn pc, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]

/-- Internal caller specs retain the reviewed normal accounting, while the
terminal condition uses the allocator's proved tight bound. -/
def tierBVectorMallocSpec (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (base : BitVec 64) :=
  { allocatorMallocSpec J svc γ A base with
    onOom := (mallocngMallocTightSpec J svc γ A base).onOom }

def tierBVectorReallocSpec (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (base : BitVec 64) :=
  mallocngReallocTightSpec J svc γ A base

theorem tierBVector_malloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : TierBProvedAllocator J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = appendWritableSvc) :
    subroutine_ok P (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (tierBVectorMallocSpec J appendWritableSvc γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 44))) := by
  rcases hAlloc with ⟨hp, rfl⟩
  have hc := tierB_malloc_tight_svc hp appendWritableSvc appendWritableSvc_valid γ P hno hsvc
  refine subroutine_ok_mono hc (fun _ _ _ hp => hp) (fun _ _ _ _ hq => ?_)
    (hoom := fun _ _ _ _ ho => ho)
  dsimp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec,
    tierBVectorMallocSpec, allocatorMallocSpec] at hq ⊢
  simp only [sepConj_assoc] at hq ⊢
  rw [satisfies_pure_sepConj] at hq ⊢
  exact ⟨⟨hq.1.1, MallocngCallAccounting.tight_to_step hq.1.2⟩, hq.2⟩

theorem tierBVector_realloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : TierBProvedAllocator J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = appendWritableSvc) :
    subroutine_ok P (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (tierBVectorReallocSpec J appendWritableSvc γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 52))) := by
  rcases hAlloc with ⟨hp, rfl⟩
  exact tierB_realloc_tight_svc hp appendWritableSvc appendWritableSvc_valid γ P hno hsvc

/-- Reachable vector allocation failure, indexed by its original request.
The initialized old block is consumed at the actual realloc call. -/
def TierBVectorGrowthOom (mpl : MultiPlacement) (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (request : Nat) (budget : MallocngBudget)
    (ivsInit : List (BitVec 64 × Nat)) (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧ request = (sc.readReg64 .x1).toNat)) ∧
    MallocngTightOomCond appendWritableSvc request budget.peakCount sc sf ∧
    ∃ ivs, sc.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs mpl)
      tp brkStart budget ivs sc ∧
      MallocngNoOrphanMappings ivsInit ivs s0.mem sc.mem

theorem tierBVectorGrowthOom_prefix {mpl : MultiPlacement} {J : MallocngIface}
    {γ : GhostName} {tp brkStart : BitVec 64} {request : Nat} {budget : MallocngBudget}
    {P : Program} {s0 sm sf : State}
    {ivs0 ivsm : List (BitVec 64 × Nat)}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = appendWritableSvc)
    (he : Steps P s0 sm)
    (hp : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : TierBVectorGrowthOom mpl J γ tp brkStart request budget ivsm sm sf) :
    TierBVectorGrowthOom mpl J γ tp brkStart request budget ivs0 s0 sf := by
  rcases ho with ⟨sc, hsc, hr, hpc, ho, ivs, he', hno⟩
  have he'' : Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sm := by
    apply Steps.of_sameHooks (Q := P) _ hs he
    intro pc
    rw [hn pc, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  exact ⟨sc, he''.trans hsc, hr, hpc, ho, ivs, he', heap_noOrphan_trans hp hno⟩

/-- Terminal vector snapshot with a true request in either entry register. -/
def TierBVectorOom (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sf : State)
    (initialIvs : List (BitVec 64 × Nat) := h.dynamicIvs) : Prop :=
  ∃ (sc : State) (request peak : Nat),
    Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧ request = (sc.readReg64 .x1).toNat)) ∧
    request ≤ heapMaxRequest n ∧ peak ≤ heapPeakCount h ∧
    MallocngOomCond appendWritableSvc request peak sc sf ∧
    HeapAllocatorBudgetAtEntry mpl h n peak s0 sc initialIvs

/-- Compose a pure caller prefix while retaining the true request bound. -/
theorem tierBVectorOom_prefix (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) {P : Program} {s0 sm sf : State}
    {ivs0 ivsm : List (BitVec 64 × Nat)}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = appendWritableSvc)
    (he : Steps P s0 sm)
    (hp : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : TierBVectorOom mpl h n sm sf ivsm) :
    TierBVectorOom mpl h n s0 sf ivs0 := by
  rcases ho with ⟨sc, request, peak, hsc, hr, hpc, hreq, hpeak, ho,
    budget, ivs, hb, hc, henv, hno⟩
  have he' : Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sm := by
    apply Steps.of_sameHooks (Q := P) _ hs he
    intro pc
    rw [hn pc, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  exact ⟨sc, request, peak, he'.trans hsc, hr, hpc, hreq, hpeak, ho,
    budget, ivs, hb, hc, henv, heap_noOrphan_trans hp hno⟩

theorem tierBVectorGrowthOom_export {mpl : MultiPlacement} {h : HeapContext}
    {n request : Nat} {budget : MallocngBudget} {s0 sf : State}
    {ivsInit : List (BitVec 64 × Nat)}
    (hreq : request ≤ heapMaxRequest n)
    (hpeak : budget.peakCount ≤ heapPeakCount h)
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (ho : TierBVectorGrowthOom mpl h.iface h.γ h.tp h.brkStart request budget ivsInit s0 sf) :
    TierBVectorOom mpl h n s0 sf ivsInit := by
  rcases ho with ⟨sc, hs, hr, hp, ho, ivs, he, hno⟩
  exact ⟨sc, request, budget.peakCount, hs, hr, hp, hreq, hpeak,
    ho.to_oomCond (Nat.le_refl _), budget, ivs, rfl, hcost, he, hno⟩

end CaseStudies.AlloyRlp.Proofs
