module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- A single capacity ceiling covers every partial successful append prefix. -/
def appendLoopCapacityBound (capacity wireLength : Nat) : Nat :=
  max capacity (2 * (capacity + wireLength) + 4)

theorem appendLoopCapacityBound_request (capacity wireLength : Nat) :
    8 * appendLoopCapacityBound capacity wireLength ≤ tierCMaxRequest (wireLength + 8 * capacity) := by
  unfold appendLoopCapacityBound tierCMaxRequest
  omega

theorem tierCMaxRequest_le_virtual (h : HeapContext) (n : Nat) :
    tierCMaxRequest n ≤ tierCVirtualReserve h n := by
  have hp : tierCMaxRequest n ≤ tierCPeakCost h n := by
    unfold tierCPeakCost tierCAddedCost
    omega
  unfold tierCVirtualReserve tierCMappedReserve MallocngLinearFactor
  omega

/-- The internal machine-size and allocator-request bounds follow from the
unchanged reviewed resource domain, rather than restricting the wire input. -/
theorem appendLoopCapacityBound_resources (h : HeapContext) (capacity wireLength : Nat)
    (s : State) (hr : TierCHeapResourcesFit h (wireLength + 8 * capacity) s) :
    appendLoopCapacityBound capacity wireLength < 2^59 ∧
    8 * appendLoopCapacityBound capacity wireLength ≤ MallocngMaxAllocSize := by
  have hv := tierCMaxRequest_le_virtual h (wireLength + 8 * capacity)
  have hb := appendLoopCapacityBound_request capacity wireLength
  unfold TierCHeapResourcesFit at hr
  constructor <;> omega

/-- The reviewed historical peak-cost allowance covers both simultaneously
live old/new vector blocks, even for the smallest input lengths. -/
theorem tierCAddedCost_two_blocks (n : Nat) :
    2 * max (tierCMaxRequest n) VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤ tierCAddedCost n := by
  have hdiv := Nat.mod_add_div n 2
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  unfold tierCAddedCost tierCAddedCount tierCMaxRequest VerifiedLibraries.Mallocng.MallocngMinBlockCost
  omega

end CaseStudies.AlloyRlp.Proofs
