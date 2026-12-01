module

public import CaseStudies.AlloyRlp.Proofs.NestedChildStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Exact sequence of the child loop's capacity updates, starting at an
arbitrary initialized length and existing allocation. -/
def nestedChildRunCapacity (capacity used : Nat) : Nat → Nat
  | 0 => capacity
  | count + 1 => nestedChildRunCapacity (nestedChildNextCapacity capacity used) (used + 1) count

/-- Exact allocation history, preserving real realloc peaks rather than
charging one final malloc or accumulating fictitious live buffers. -/
def nestedChildRunBudget (capacity : Nat) (bs : List (BitVec 8))
    (values : List UInt8) (b : MallocngBudget) : MallocngBudget :=
  match values with
  | [] => b
  | value :: values => nestedChildRunBudget (nestedChildNextCapacity capacity bs.length)
      (bs ++ [value.toBitVec]) values (nestedChildNextBudget capacity bs b)

theorem nestedChildRunCapacity_reviewed (used count : Nat) :
    nestedChildRunCapacity (tierCVecCapacity 8 0 used) used count = tierCVecCapacity 8 0 (used + count) := by
  induction count generalizing used with
  | zero => simp [nestedChildRunCapacity]
  | succ count ih =>
    have hn : nestedChildNextCapacity (tierCVecCapacity 8 0 used) used =
        tierCVecCapacity 8 0 (used + 1) := by
      simp only [nestedChildNextCapacity, tierCVecCapacity, Nat.max_comm]
    simpa only [nestedChildRunCapacity, hn, Nat.add_assoc, Nat.add_comm 1] using ih (used + 1)

/-- A terminal OOM records the genuine reachable stock call and its exact
peak, with the already proved finite request bound. This is internal only;
it does not extend the reviewed Tier C total-return contract. -/
def NestedChildLoopOom [RlpTierCHeapPlaced] (n : Nat) (s0 sf : State) : Prop :=
  ∃ request peak : Nat, request ≤ heapMaxRequest n + MaxAlignedAllocAlign ∧
    NestedOuterGrowthOom request peak s0 sf

theorem nestedChildLoopOom_prefix [RlpTierCHeapPlaced] {n : Nat}
    {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sm) (ho : NestedChildLoopOom n sm sf) : NestedChildLoopOom n s0 sf := by
  rcases ho with ⟨request, peak, hb, ho⟩
  exact ⟨request, peak, hb, nestedOuterGrowthOom_prefix hn hs he ho⟩

end CaseStudies.AlloyRlp.Proofs
