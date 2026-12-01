module

public import CaseStudies.AlloyRlp.Proofs.TierCWordEncodeResources
public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedBudget
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option autoImplicit false

/-- All live child copies and the descriptor copy fit the shape-sensitive
profile, including historical peaks before the output allocation. -/
theorem nestedInput_funding_peaks (h : HeapContext) (values : List (List UInt8)) :
    let b := nestedInputBudget values (mallocngAllocBudget true (24 * values.length) h.budget)
    b.peakCost ≤ tierCFundingPeakCost h (tierCNestedEncodeFundingProfile values) ∧
      b.peakCount ≤ tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values) := by
  have ha := nestedInputBudget_fields values
    (mallocngAllocBudget true (24 * values.length) h.budget)
  simp only [mallocngAllocBudget, ↓reduceIte] at ha
  dsimp only
  simp only [mallocngAllocBudget, ↓reduceIte]
  unfold tierCFundingPeakCost tierCFundingPeakCount tierCFundingAddedCost
    tierCFundingAddedCount tierCNestedEncodeFundingProfile
  dsimp only
  omega

/-- Every old caller is admitted by the new nested encode/length funding. -/
theorem tierCNestedEncodeFundingResourcesFit_of_heap (h : HeapContext)
    (values : List (List UInt8)) (s : State)
    (hf : TierCHeapResourcesFit h (tierCNestedSize values) s) :
    TierCFundingResourcesFit h (tierCNestedEncodeFundingProfile values) s := by
  apply tierCFundingResourcesFit_refine
  apply tierCProfileResourcesFit_mono h _ (tierCDefaultProfile (tierCNestedSize values)) s (hf := hf)
  · change 2 * tierCNestedSize values + 32 ≤ 64 * tierCNestedSize values + 256
    omega
  · have hc := tierCBlockCount_bound (values.map List.length)
    simp only [List.length_map] at hc
    change tierCBlockCount (values.map List.length) + 1 ≤ tierCNestedSize values / 2 + 8
    unfold tierCNestedSize
    omega
  · have hc := tierCBlockCost_bound (values.map List.length)
    simp only [List.length_map] at hc
    change max (24 * values.length) VerifiedLibraries.Mallocng.MallocngMinBlockCost + tierCBlockCost (values.map List.length) ≤
      (tierCNestedSize values / 2 + 8) * VerifiedLibraries.Mallocng.MallocngMinBlockCost + (64 * tierCNestedSize values + 256)
    unfold tierCNestedSize VerifiedLibraries.Mallocng.MallocngMinBlockCost at *
    omega

/-- Funding itself proves all descriptor, child, and encoded-length guards. -/
theorem nestedEncode_funding_resources (h : HeapContext) (values : List (List UInt8)) (s : State)
    (hf : TierCFundingResourcesFit h (tierCNestedEncodeFundingProfile values) s) :
    24 * values.length < 2^63 ∧
    24 * values.length ≤ tierCFundingMaxRequest (tierCNestedEncodeFundingProfile values) ∧
    nestedListPayloadLength values < 2^64 ∧
    ∀ bs ∈ values, bs.length < 2^63 ∧
      bs.length ≤ tierCFundingMaxRequest (tierCNestedEncodeFundingProfile values) ∧
      byteListPayloadLength bs < 2^64 := by
  have hm := hf.1
  change 2 * (16 * values.length + (values.map List.length).sum) + 32 ≤
    0x7fffffffffffeffe at hm
  have hchild : ∀ bs ∈ values, 2 * bs.length < 2^64 := by
    intro bs hmem
    have hl := nested_input_child_length values bs hmem
    omega
  have hsum := nestedListPayloadLength_bound values hchild
  refine ⟨by omega, ?_, by omega, ?_⟩
  · change 24 * values.length ≤ 2 * (16 * values.length + (values.map List.length).sum) + 32
    omega
  · intro bs hmem
    have hl := nested_input_child_length values bs hmem
    have hp := byteListPayloadLength_bounds bs
    change bs.length < 2^63 ∧
      bs.length ≤ 2 * (16 * values.length + (values.map List.length).sum) + 32 ∧ _
    omega

/-- Numeric adapter for the original helper, with its unchanged size guards. -/
theorem nestedInput_funding_resources (h : HeapContext) (values : List (List UInt8)) (s : State)
    (hf : TierCFundingResourcesFit h (tierCNestedEncodeFundingProfile values) s) :
    24 * values.length < 2^63 ∧ 24 * values.length ≤ MallocngMaxAllocSize ∧
      ∀ v ∈ values, v.length < 2^63 ∧ v.length ≤ MallocngMaxAllocSize := by
  have hr := nestedEncode_funding_resources h values s hf
  refine ⟨hr.1, Nat.le_trans hr.2.1 hf.1, ?_⟩
  intro v hv
  exact ⟨(hr.2.2.2 v hv).1, Nat.le_trans (hr.2.2.2 v hv).2.1 hf.1⟩

theorem nestedLength_funding_resources (h : HeapContext) (values : List (List UInt8)) (s : State)
    (hf : TierCFundingResourcesFit h (tierCNestedEncodeFundingProfile values) s) :
    24 * values.length < 2^64 ∧ nestedListPayloadLength values < 2^64 ∧
      ∀ bs ∈ values, bs.length < 2^64 ∧ byteListPayloadLength bs < 2^64 := by
  have hr := nestedEncode_funding_resources h values s hf
  refine ⟨by omega, hr.2.2.1, ?_⟩
  intro bs hm
  exact ⟨by have := (hr.2.2.2 bs hm).1; omega, (hr.2.2.2 bs hm).2.2⟩

/-- The canonical output fits the same linear maximum request. -/
theorem nestedEncode_funding_output_request (values : List (List UInt8))
    (hchildren : ∀ bs ∈ values, 2 * bs.length < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength values⟩ +
      nestedListPayloadLength values < 2^63) :
    headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values ≤
      tierCFundingMaxRequest (tierCNestedEncodeFundingProfile values) := by
  have hp := nestedListPayloadLength_bound values hchildren
  have hn : (BitVec.ofNat 64 (nestedListPayloadLength values)).toNat = nestedListPayloadLength values := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hh := headerLength_bounds true (BitVec.ofNat 64 (nestedListPayloadLength values))
  rw [hn] at hh
  change _ ≤ 2 * (16 * values.length + (values.map List.length).sum) + 32
  omega

/-- The minimum cost is charged only for actual nonzero requests. -/
theorem tierCBlockCost_count_bound (requests : List Nat) :
    tierCBlockCost requests ≤ requests.sum + VerifiedLibraries.Mallocng.MallocngMinBlockCost * tierCBlockCount requests := by
  induction requests with
  | nil => simp [tierCBlockCost, tierCBlockCount]
  | cons r rs ih =>
    simp only [tierCBlockCost_cons, tierCBlockCount_cons, List.sum_cons]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte, Nat.zero_add]
      exact ih
    · simp only [hr, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      omega

/-- The remaining count charge depends on nonempty children, independently
of the amount of borrowed payload. -/
theorem tierCNestedEncodeFunding_cost_bound (h : HeapContext) (values : List (List UInt8)) :
    tierCFundingPeakCost h (tierCNestedEncodeFundingProfile values) ≤
      2 * tierCNestedSize values +
      65536 * tierCBlockCount (values.map List.length) +
      max h.budget.peakCost (h.budget.liveCost + 65536) := by
  have hc := tierCBlockCost_count_bound (values.map List.length)
  unfold tierCFundingPeakCost tierCFundingAddedCost tierCNestedEncodeFundingProfile tierCNestedSize
  dsimp only
  unfold VerifiedLibraries.Mallocng.MallocngMinBlockCost at hc ⊢
  omega

/-- Maximum per-call reserve is linear in useful input and actual child count. -/
theorem tierCNestedEncodeFunding_step_bound (h : HeapContext) (values : List (List UInt8)) :
    tierCFundingStepReserve h (tierCNestedEncodeFundingProfile values) ≤
      2 * tierCNestedSize values + 33566751 +
        4096 * tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values) := by
  have hp : pageAlignUp (2 * tierCNestedSize values + 32 + 8192) ≤
      2 * tierCNestedSize values + 32 + 8192 + 4095 := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.div_mul_le_self _ _
  unfold tierCFundingStepReserve tierCFundingMaxRequest tierCNestedEncodeFundingProfile
    MallocngStepBound MallocngBaseOverhead at *
  dsimp only at *
  omega

/-- Six bytes per borrowed byte plus the remaining per-nonempty-child charge.
This is linear in payload at fixed child count; it does not assert a small
constant for arbitrarily many tiny children. -/
theorem tierCNestedEncodeFunding_physical_bound (h : HeapContext) (values : List (List UInt8)) :
    let c := tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values)
    tierCFundingPhysicalReserve h (tierCNestedEncodeFundingProfile values) ≤
      6 * tierCNestedSize values + 91291710 +
      65536 * tierCBlockCount (values.map List.length) +
      max h.budget.peakCost (h.budget.liveCost + 65536) +
      24576 * ((88 + 8 * c) / 101) + 1056768 * c := by
  dsimp only
  have hs := tierCNestedEncodeFunding_step_bound h values
  have hc := tierCNestedEncodeFunding_cost_bound h values
  have hb : tierCFundingFootprint h (tierCNestedEncodeFundingProfile values) ≤
      tierCCountFootprint (tierCFundingPeakCost h (tierCNestedEncodeFundingProfile values))
        (tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values)) := by
    change min _ _ ≤ _
    exact Nat.min_le_right _ _
  unfold tierCFundingPhysicalReserve tierCCountFootprint at *
  omega

/-- The gap envelope is linear in borrowed bytes at fixed nonempty-child
count. Its count-times-size product remains explicit. -/
theorem tierCNestedEncodeFunding_virtual_bound (h : HeapContext) (values : List (List UInt8)) :
    let c := tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values)
    let k := h.staticIvs.length + 80 + 2 * c
    let base := 33566751 + 4096 * c
    tierCFundingVirtualReserve h (tierCNestedEncodeFundingProfile values) ≤
      (100 + 2 * k) * tierCNestedSize values + 65536 + (h.staticIvs.map Prod.snd).sum +
      33554432 + 48 * (65536 * tierCBlockCount (values.map List.length) +
        max h.budget.peakCost (h.budget.liveCost + 65536)) + (k + 2) * base + k * 4096 := by
  dsimp only
  have hs := tierCNestedEncodeFunding_step_bound h values
  have hc := tierCNestedEncodeFunding_cost_bound h values
  have hm := Nat.mul_le_mul_left 48 hc
  have hk := Nat.mul_le_mul_left
    (h.staticIvs.length + 80 + 2 * tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values))
    (show tierCFundingStepReserve h (tierCNestedEncodeFundingProfile values) + 4096 ≤
      2 * tierCNestedSize values + (33566751 +
        4096 * tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values)) + 4096 by omega)
  unfold tierCFundingVirtualReserve tierCFundingMappedReserve MallocngBaseOverhead MallocngLinearFactor
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
  omega

/-- Exact obstruction retained by the ghost cost: every nonzero child
request still contributes the allocator's 64 KiB minimum. -/
theorem tierCNestedEncodeFunding_physical_child_lower (h : HeapContext) (values : List (List UInt8)) :
    65536 * tierCBlockCount (values.map List.length) ≤
      tierCFundingPhysicalReserve h (tierCNestedEncodeFundingProfile values) := by
  have hcost : ∀ requests : List Nat,
      65536 * tierCBlockCount requests ≤ tierCBlockCost requests := by
    intro requests
    induction requests with
    | nil => simp [tierCBlockCount, tierCBlockCost]
    | cons r rs ih =>
      simp only [tierCBlockCount_cons, tierCBlockCost_cons]
      by_cases hr : r = 0
      · simp only [hr, ↓reduceIte, Nat.zero_add]; exact ih
      · simp only [hr, ↓reduceIte, Nat.mul_add, Nat.mul_one]
        unfold VerifiedLibraries.Mallocng.MallocngMinBlockCost
        omega
  have hk : tierCBlockCost (values.map List.length) ≤
      tierCFundingPeakCost h (tierCNestedEncodeFundingProfile values) := by
    unfold tierCFundingPeakCost tierCFundingAddedCost tierCNestedEncodeFundingProfile
    dsimp only
    omega
  have hf : tierCFundingPeakCost h (tierCNestedEncodeFundingProfile values) ≤
      tierCFundingFootprint h (tierCNestedEncodeFundingProfile values) := by
    change _ ≤ min _ _
    apply Nat.le_min.mpr
    constructor
    · unfold MallocngBaseOverhead MallocngLinearFactor; omega
    · unfold tierCCountFootprint; omega
  have := hcost (values.map List.length)
  unfold tierCFundingPhysicalReserve
  omega

/-- The remaining VA product is explicit even after using actual child count. -/
theorem tierCNestedEncodeFunding_virtual_child_lower (h : HeapContext) (values : List (List UInt8)) :
    4 * tierCNestedSize values * tierCBlockCount (values.map List.length) ≤
      tierCFundingVirtualReserve h (tierCNestedEncodeFundingProfile values) := by
  have hc : 2 * tierCBlockCount (values.map List.length) ≤
      h.staticIvs.length + 80 + 2 * tierCFundingPeakCount h (tierCNestedEncodeFundingProfile values) := by
    simp only [tierCFundingPeakCount, tierCFundingAddedCount, tierCNestedEncodeFundingProfile]
    omega
  have hs : 2 * tierCNestedSize values ≤
      tierCFundingStepReserve h (tierCNestedEncodeFundingProfile values) + 4096 := by
    have hp := pageAlignUp_le (2 * tierCNestedSize values + 32 + 8192)
    unfold tierCFundingStepReserve tierCFundingMaxRequest tierCNestedEncodeFundingProfile MallocngStepBound
    dsimp only at *
    omega
  have hm := Nat.mul_le_mul hc hs
  unfold tierCFundingVirtualReserve
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at hm ⊢
  omega

end CaseStudies.AlloyRlp.Proofs
