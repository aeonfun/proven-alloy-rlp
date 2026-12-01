module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBounds
public import CaseStudies.AlloyRlp.Proofs.HeaderRawResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The raw decoder allocates only its successful list result's descriptors.
Strings, malformed lists and header errors require no allocation. -/
theorem raw_spans_length_le (bytes : List UInt8) :
    (decodeRawResult bytes).spans.length ≤ bytes.length := by
  cases hh : decodeHeader bytes with
  | error e => simp [decodeRawResult, decodeRaw, hh, Except.mapError, Except.bind, Bind.bind]
  | ok result =>
    rcases result with ⟨header, off⟩
    have hb := decodeHeader_bounds bytes header off hh
    by_cases hl : header.list = true
    · cases hs : rawItemSpans ((bytes.drop off).take header.payloadLength).length off
        ((bytes.drop off).take header.payloadLength) with
      | error e =>
        simp only [List.length_take, List.length_drop] at hs
        simp [decodeRawResult, decodeRaw, hh, hl, hs, Except.mapError, Except.bind, Bind.bind]
      | ok spans =>
        have hc := (Raw.spans_shape _ _ _ spans hs).2.1
        simp only [List.length_take, List.length_drop] at hc hs
        simpa [decodeRawResult, decodeRaw, hh, hl, hs, Except.mapError, Except.bind, Bind.bind] using
          (show spans.length ≤ bytes.length by omega)
    · simp [decodeRawResult, decodeRaw, hh, hl, Except.mapError, Except.bind, Bind.bind]

/-- Old resource sufficiency implies the exact raw profile for every
possible output count, in arbitrary entry heaps and memory layouts. -/
theorem tierCRawResourcesFit_of_heap (h : HeapContext) (n count : Nat) (s : State)
    (hc : count ≤ n) (hf : TierCHeapResourcesFit h n s) : TierCRawResourcesFit h count s := by
  have hrequest : 16 * count ≤ tierCMaxRequest n := by unfold tierCMaxRequest; omega
  have hcount : tierCRawPeakCount h ≤ tierCPeakCount h n := by
    unfold tierCRawPeakCount tierCPeakCount tierCAddedCount
    omega
  have hcost : tierCRawPeakCost h count ≤ tierCPeakCost h n := by
    have hb := (Raw.raw_requests_bound n count hc).2
    unfold tierCRawPeakCost tierCPeakCost
    omega
  have hstep : tierCRawStepReserve h count ≤ tierCStepReserve h n :=
    Raw.tierC_stepBound_le h n (16 * count) (tierCRawPeakCount h) hrequest hcount
  have hmapped : tierCRawMappedReserve h count ≤ tierCMappedReserve h n := by
    have hmul := Nat.mul_le_mul_left MallocngLinearFactor hcost
    unfold tierCRawMappedReserve tierCMappedReserve
    omega
  have hphys : tierCRawPhysicalCharge h count ≤ tierCMappedReserve h n := by
    have hp := pageAlignUp_le (tierCMaxRequest n + 8192)
    have he : h.budget.peakCount ≤ tierCRawPeakCount h := Nat.le_max_left _ _
    unfold tierCRawPhysicalCharge tierCMappedReserve tierCStepReserve MallocngStepBound
      MallocngBaseOverhead tierCMaxRequest at *
    omega
  have hvirtual : tierCRawVirtualReserve h count ≤ tierCVirtualReserve h n := by
    have hmul : (h.staticIvs.length + 80 + 2 * tierCRawPeakCount h) *
        (tierCRawStepReserve h count + 4096) ≤
        (h.staticIvs.length + 80 + 2 * tierCPeakCount h n) * (tierCStepReserve h n + 4096) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold tierCRawVirtualReserve tierCVirtualReserve
    omega
  exact ⟨Nat.le_trans hrequest hf.1, by have := hf.2.1; omega,
    hf.2.2.1, hf.2.2.2.1, Nat.le_trans hvirtual hf.2.2.2.2⟩

/-- Physical reserve is at most 48 bytes per output descriptor plus an
explicit constant depending only on the entry heap. -/
theorem tierCRaw_physical_linear (h : HeapContext) (count : Nat) :
    tierCRawPhysicalCharge h count + tierCRawStepReserve h count ≤
      48 * count + 37765120 + 2048 * h.budget.peakCount + 6144 * tierCRawPeakCount h := by
  have hp : pageAlignUp (16 * count + 8192) ≤ 16 * count + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  unfold tierCRawPhysicalCharge tierCRawStepReserve MallocngStepBound MallocngBaseOverhead
  omega

/-- A caller may reserve for any upper bound on the actual descriptor count. -/
theorem tierCRawResourcesFit_mono (h : HeapContext) (small large : Nat) (s : State)
    (hc : small ≤ large) (hf : TierCRawResourcesFit h large s) :
    TierCRawResourcesFit h small s := by
  have hcost : tierCRawPeakCost h small ≤ tierCRawPeakCost h large := by
    unfold tierCRawPeakCost
    omega
  have hstep : tierCRawStepReserve h small ≤ tierCRawStepReserve h large :=
    Raw.raw_stepBound_le h large (16 * small) (tierCRawPeakCount h) (by omega) (by omega)
  have hphys : tierCRawPhysicalCharge h small ≤ tierCRawPhysicalCharge h large := by
    unfold tierCRawPhysicalCharge
    omega
  have hmapped : tierCRawMappedReserve h small ≤ tierCRawMappedReserve h large := by
    have hmul := Nat.mul_le_mul_left MallocngLinearFactor hcost
    unfold tierCRawMappedReserve
    omega
  have hvirtual : tierCRawVirtualReserve h small ≤ tierCRawVirtualReserve h large := by
    have hmul := Nat.mul_le_mul_left (h.staticIvs.length + 80 + 2 * tierCRawPeakCount h)
      (show tierCRawStepReserve h small + 4096 ≤ tierCRawStepReserve h large + 4096 by omega)
    unfold tierCRawVirtualReserve
    omega
  exact ⟨by have := hf.1; omega, by have := hf.2.1; omega,
    hf.2.2.1, hf.2.2.2.1, Nat.le_trans hvirtual hf.2.2.2.2⟩

end CaseStudies.AlloyRlp.Proofs
