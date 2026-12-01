module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotPotential
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBounds

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Two exact descriptor allocations fit the reviewed physical reserve.
No invariant on arbitrary initial permission combinations is needed. -/
theorem raw_decoder_physical_reserve (ctx : HeapContext) (n count : Nat) (hc : count ≤ n) :
    rawDecoderPhysicalBound (16 * count) ctx.budget ≤ tierCMappedReserve ctx n := by
  have hp0 : ctx.budget.peakCount ≤ tierCPeakCount ctx n := Nat.le_max_left _ _
  have hp1 : (mallocngAllocBudget true (16 * count) ctx.budget).peakCount ≤ tierCPeakCount ctx n := by
    simp only [mallocngAllocBudget, ↓reduceIte, tierCPeakCount, tierCAddedCount]
    omega
  have hpg := pageAlignUp_le (tierCMaxRequest n + 8192)
  unfold rawDecoderPhysicalBound rawMallocPhysicalBound
  unfold tierCMappedReserve tierCStepReserve MallocngStepBound MallocngBaseOverhead MallocngLinearFactor
  unfold tierCMaxRequest at *
  omega

/-- The scalar charge proved along the actual two-call trace is exactly the
new physical charge, including the entry heap's historical count. -/
theorem raw_decoder_physical_charge (ctx : HeapContext) (count : Nat) :
    rawDecoderPhysicalBound (16 * count) ctx.budget = tierCRawPhysicalCharge ctx count := by
  simp only [rawDecoderPhysicalBound, rawMallocPhysicalBound, mallocngAllocBudget,
    ↓reduceIte, tierCRawPhysicalCharge, tierCRawPeakCount]
  omega

end CaseStudies.AlloyRlp.Proofs.Raw
