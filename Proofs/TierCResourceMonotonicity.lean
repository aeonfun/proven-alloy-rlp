module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.TierCHeapResources
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Only a validated list extent is charged. The outside suffix is excluded. -/
theorem tierC_decode_size_of_list (bytes : List UInt8) (header : Header) (off : Nat)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) :
    tierCDecodeSize bytes = off + header.payloadLength := by
  simp only [tierCDecodeSize, hh, hl, ↓reduceIte]

theorem tierC_decode_size_le (bytes : List UInt8) : tierCDecodeSize bytes ≤ bytes.length := by
  cases hh : decodeHeader bytes with
  | error e => simp only [tierCDecodeSize, hh, Nat.zero_le]
  | ok pair =>
    rcases pair with ⟨header, off⟩
    have hb := decodeHeader_bounds bytes header off hh
    simp only [tierCDecodeSize, hh]
    split <;> omega

/-- Reducing the resource index reduces every default-envelope quantity.
This is useful when charging a consumed item instead of its borrowed suffix. -/
theorem tierC_resource_bounds_mono (h : HeapContext) (small large : Nat) (hle : small ≤ large) :
    tierCMaxRequest small ≤ tierCMaxRequest large ∧
      tierCAddedCount small ≤ tierCAddedCount large ∧
      tierCPeakCount h small ≤ tierCPeakCount h large ∧
      tierCPeakCost h small ≤ tierCPeakCost h large ∧
      tierCStepReserve h small ≤ tierCStepReserve h large ∧
      tierCMappedReserve h small ≤ tierCMappedReserve h large ∧
      tierCVirtualReserve h small ≤ tierCVirtualReserve h large := by
  have hreq : tierCMaxRequest small ≤ tierCMaxRequest large := by unfold tierCMaxRequest; omega
  have hcount : tierCAddedCount small ≤ tierCAddedCount large := by unfold tierCAddedCount; omega
  have hpc : tierCPeakCount h small ≤ tierCPeakCount h large := by unfold tierCPeakCount; omega
  have hcost : tierCPeakCost h small ≤ tierCPeakCost h large := by
    have hm := Nat.mul_le_mul_right VerifiedLibraries.Mallocng.MallocngMinBlockCost hcount
    unfold tierCPeakCost tierCAddedCost
    omega
  have hstep : tierCStepReserve h small ≤ tierCStepReserve h large :=
    tierC_stepBound_le h large (tierCMaxRequest small) (tierCPeakCount h small) hreq hpc
  have hmap : tierCMappedReserve h small ≤ tierCMappedReserve h large := by
    have hm := Nat.mul_le_mul_left MallocngLinearFactor hcost
    unfold tierCMappedReserve
    omega
  have hv : tierCVirtualReserve h small ≤ tierCVirtualReserve h large := by
    have hm := Nat.mul_le_mul
      (show h.staticIvs.length + 80 + 2 * tierCPeakCount h small ≤
        h.staticIvs.length + 80 + 2 * tierCPeakCount h large by omega)
      (show tierCStepReserve h small + 4096 ≤ tierCStepReserve h large + 4096 by omega)
    unfold tierCVirtualReserve
    omega
  exact ⟨hreq, hcount, hpc, hcost, hstep, hmap, hv⟩

/-- Every state admitted by a larger default reserve remains admitted when
only a smaller input prefix is charged. No memory-layout premise changes. -/
theorem tierCHeapResourcesFit_mono (h : HeapContext) (small large : Nat) (s : State)
    (hle : small ≤ large) (hf : TierCHeapResourcesFit h large s) :
    TierCHeapResourcesFit h small s := by
  obtain ⟨hreq, _, _, _, hstep, hmap, hv⟩ := tierC_resource_bounds_mono h small large hle
  exact ⟨Nat.le_trans hreq hf.1, by have := hf.2.1; omega,
    hf.2.2.1, hf.2.2.2.1, Nat.le_trans hv hf.2.2.2.2⟩

/-- Existing budget postconditions can be retained when execution is funded
from a smaller consumed-item index. The live allocation equations stay exact. -/
theorem tierCHeapBudgetPost_mono (h : HeapContext) (small large : Nat)
    (removed added : List Nat) (after : MallocngBudget)
    (hle : small ≤ large) (hp : TierCHeapBudgetPost h small removed added after) :
    TierCHeapBudgetPost h large removed added after := by
  obtain ⟨hreq, hcount, hpc, hcost, _, _, _⟩ := tierC_resource_bounds_mono h small large hle
  rcases hp with ⟨hrc, hrk, hlc, hlk, hpc0, hpc1, hpk0, hpk1, hac, has, har⟩
  exact ⟨hrc, hrk, hlc, hlk, hpc0, Nat.le_trans hpc1 hpc, hpk0,
    Nat.le_trans hpk1 hcost, Nat.le_trans hac hcount, Nat.le_trans has hreq,
    fun request hr => Nat.le_trans (har request hr) hreq⟩

/-- Widening the numeric envelope preserves all nested output ownership. -/
theorem tierCNestedOutput_mono (h : HeapContext) (small large : Nat) (out : BitVec 64)
    (r : NestedResult) (budget : MallocngBudget) (hle : small ≤ large) :
    tierCNestedOutput h small out r budget ⊢ tierCNestedOutput h large out r budget := by
  unfold tierCNestedOutput
  split
  · exact sepConj_mono_right (Entails.pure_mono
      (tierCHeapBudgetPost_mono h small large [] [] budget hle))
  · apply Entails.sepExists_mono; intro data
    apply Entails.sepExists_mono; intro capacity
    apply Entails.sepExists_mono; intro allocs
    dsimp only
    apply sepConj_mono_right
    apply sepConj_mono_right
    apply sepConj_mono_left
    apply Entails.pure_mono
    rintro ⟨hlen, hshape, hcap, hb⟩
    exact ⟨hlen, hshape, hcap, tierCHeapBudgetPost_mono h small large _ _ budget hle hb⟩

end CaseStudies.AlloyRlp.Proofs
