module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorGrow
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- At a full outer vector, each decoded child consumed at least one input
byte. The original reviewed request envelope supplies every numeric guard
needed by the real 24-byte-descriptor growth routines. -/
theorem nestedOuter_grow_resources (h : HeapContext) (n capacity : Nat) (s : State)
    (hfit : TierCHeapResourcesFit h n s) (hcount : capacity ≤ n) :
    capacity < 2^57 ∧ max (2 * capacity) 4 < 2^58 ∧
      24 * max (2 * capacity) 4 ≤ tierCMaxRequest n ∧
      24 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize := by
  have hm := hfit.1
  change 64 * n + 256 ≤ 0x7fffffffffffeffe at hm
  have hrequest : 24 * max (2 * capacity) 4 ≤ tierCMaxRequest n := by
    unfold tierCMaxRequest
    omega
  exact ⟨by omega, by omega, hrequest, Nat.le_trans hrequest hfit.1⟩

/-- Refined backing retains the same request and capacity guards. -/
theorem nestedOuter_grow_resources_refined (h : HeapContext) (n capacity : Nat) (s : State)
    (hfit : TierCNestedDecodeResourcesFit h n s) (hcount : capacity ≤ n) :
    capacity < 2^57 ∧ max (2 * capacity) 4 < 2^58 ∧
      24 * max (2 * capacity) 4 ≤ tierCMaxRequest n ∧
      24 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize := by
  have hm := hfit.1
  change 64 * n + 256 ≤ 0x7fffffffffffeffe at hm
  have hrequest : 24 * max (2 * capacity) 4 ≤ tierCMaxRequest n := by
    unfold tierCMaxRequest
    omega
  exact ⟨by omega, by omega, hrequest, Nat.le_trans hrequest hfit.1⟩

/-- The reviewed capacity recurrence always owns enough descriptor slots.
This is the independent shape used when matching machine growth to Spec. -/
theorem tierCVecCapacity_ge (minimum initial length : Nat) (hmin : 0 < minimum) :
    length ≤ tierCVecCapacity minimum initial length := by
  induction length with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [tierCVecCapacity]
    split
    · omega
    · rename_i hg
      by_cases hz : n = 0
      · subst n
        simp only [tierCVecCapacity] at *
        omega
      · omega

end CaseStudies.AlloyRlp.Proofs
