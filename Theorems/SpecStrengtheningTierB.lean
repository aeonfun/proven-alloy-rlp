module

public import CaseStudies.AlloyRlp.Spec.TierBTarget
public import CaseStudies.AlloyRlp.Spec.HeapNoOomContracts
import ProofLib.Hoare.Model
import ProofLib.SepLogic

/-!
The stale-target cleanup replaces unproved draft targets, not a machine contract.
No `new → old` strengthening lemma applies to these removed targets:

* The six old `MallocngTopFacts` targets quantified over arbitrary interfaces.
  `Testing/StaleTierBTargets.lean` retains them with `Stale` names, and
  `Testing/StaleHeapVecU8BoundaryWitness.lean` retains the explicit counterexample
  to the old Vec<u8> target. A proved target cannot imply that refuted statement.
* The old `DecodeVecU8CorrectConcrete` assumed an allocator contract at every
  placement, including invalid ones. `Testing/StaleAllocatorEntryCountermodel.lean`
  disproves that premise, and `Testing/StaleTierBTargetChecks.lean` proves the
  resulting target vacuous.
* The new twelve named Props copy exactly the previously exported theorem types:
  six at `mallocngIface` with the `Placeable`-guarded allocator premise, and six
  with that premise discharged. Their public theorems now have those Props as
  their declared types. Existing applications and NonVacuity certificates retain
  their definitions and concrete witnesses.

`heapCallSpec`, `HeapResourcesFit`, results, ownership and allowed outcomes are
unchanged by this cleanup. Separately, the OOM strengthening below adds the
actual allocator-entry heap, its bounded budget snapshot, and the
no-orphan mapping chain from export entry to that heap. Its two
refinement lemmas retain exactly the previous allowed outcomes.
`heapEntryMallocngAddrs` and `HeapAllocatorBudgetAtEntry` are new helpers, not
replacements of previous contracts, so no separate old-contract implication
applies to them. The historical raw per-call conversion is also retained in
`Testing/StaleHeaderRawTerminalOom.lean`; its current production composition
uses the already proved Tier C no-OOM execution instead.
All six Tier B exports now use heapNoOomCallSpec with the same pre
and normal post. The parameterized heapNoOomCallSpec_strengthens below proves
outcome refinement for all six exports and both versions of each target.
-/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- For every Tier B export, the same precondition and normal
ownership/budget postcondition remain. Only the terminal OOM alternative is
removed. This parameterized implication covers all six changed export
pairs, including both guarded and unconditional target Props. -/
theorem heapNoOomCallSpec_strengthens (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (R : SepProp) (s0 sf : State) :
    SubroutineOutcome (heapNoOomCallSpec mpl h args bytes initial width result) m R s0 sf →
    SubroutineOutcome (heapCallSpec mpl h args bytes initial width result) m R s0 sf := by
  intro ho
  rcases ho with hr | hp | he | ⟨_, hm⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact False.elim (not_satisfies_false_sepConj hm)

/-- Dropping the entry-budget snapshot recovers exactly the old OOM
alternative. No request bound or upstream allocator clause has been relaxed. -/
theorem HeapAllocatorTerminalOom_strengthens (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sf : State) :
    HeapAllocatorTerminalOom mpl h n s0 sf →
      ∃ (sc : State) (request peak : Nat),
        Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
        sc.status = .Running ∧
        ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
          (sc.pc = mpl.base 52 ∧
            request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
        request ≤ heapMaxRequest n + MaxAlignedAllocAlign ∧
        peak ≤ heapPeakCount h ∧
        MallocngOomCond Syscall.standard request peak sc sf := by
  rintro ⟨sc, request, peak, hs, hr, hp, hreq, hpeak, ho, _⟩
  exact ⟨sc, request, peak, hs, hr, hp, hreq, hpeak, ho⟩

/-- Outcome refinement for all six Tier B heap contracts: identical normal,
panic and exit clauses, and a strictly more constrained terminal OOM clause.
The old contract is written as a record update so its precondition is also
literally unchanged. -/
theorem heapCallSpec_strengthens (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (R : SepProp) (s0 sf : State) :
    SubroutineOutcome (heapCallSpec mpl h args bytes initial width result) m R s0 sf →
    SubroutineOutcome
      { heapCallSpec mpl h args bytes initial width result with
        onOom := fun _ si se => ⌜∃ (sc : State) (request peak : Nat),
          Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) si sc ∧
          sc.status = .Running ∧
          ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
            (sc.pc = mpl.base 52 ∧
              request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
          request ≤ heapMaxRequest bytes.length + MaxAlignedAllocAlign ∧
          peak ≤ heapPeakCount h ∧
          MallocngOomCond Syscall.standard request peak sc se⌝ }
      m R s0 sf := by
  intro ho
  rcases ho with hr | hp | he | ⟨hst, hm⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · refine Or.inr (Or.inr (Or.inr ⟨hst, ?_⟩))
    simp only [heapCallSpec, satisfies_pure_sepConj] at hm ⊢
    exact ⟨HeapAllocatorTerminalOom_strengthens mpl h bytes.length s0 sf hm.1, hm.2⟩

end CaseStudies.AlloyRlp
