module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Both actual allocation requests together fit within the existing reviewed
envelope. This derives bounds from arbitrary u64 values and the reviewed
encoded-size guard, without a caller wire-format or allocator premise. -/
theorem tierCVecU64_encode_sizes (values : List (BitVec 64))
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63) :
    0 < headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values ∧
      8 * values.length + headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values ≤
        tierCMaxRequest (8 * values.length) := by
  have hp := u64PayloadLength_bound values
  have hn : (BitVec.ofNat 64 (u64PayloadLength values)).toNat = u64PayloadLength values := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hh := headerLength_bounds true (BitVec.ofNat 64 (u64PayloadLength values))
  rw [hn] at hh
  unfold tierCMaxRequest
  omega

/-- The exact output request is bounded by the fixed-count funding profile. -/
theorem tierCVecU64_encode_linear_sizes (values : List (BitVec 64))
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63) :
    0 < headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values ∧
      headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values ≤
        tierCProfileMaxRequest (tierCWordEncodeProfile values.length) := by
  have hp := u64PayloadLength_bound values
  have hh := headerLength_bounds true (BitVec.ofNat 64 (u64PayloadLength values))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hh
  simp only [tierCProfileMaxRequest, tierCWordEncodeProfile] at *
  omega

/-- Only the borrowed-word copy is live before the output malloc. The
postcondition continues to record the larger historical peak after it. -/
theorem tierCVecU64_encode_linear_copy_peaks (h : HeapContext) (words : Nat) :
    (mallocngAllocBudget true (8 * words) h.budget).peakCost ≤
        tierCProfilePeakCost h (tierCWordEncodeProfile words) ∧
      (mallocngAllocBudget true (8 * words) h.budget).peakCount ≤
        tierCProfilePeakCount h (tierCWordEncodeProfile words) := by
  simp only [mallocngAllocBudget, ↓reduceIte, tierCProfilePeakCost, tierCProfilePeakCount,
    tierCProfileAddedCost, tierCProfileAddedCount, tierCWordEncodeProfile]
  omega

/-- Exact two-allocation/one-free accounting: only the output stays live,
while both genuine temporary peaks remain in the reviewed budget bound. -/
theorem tierCVecU64_encode_budget (h : HeapContext) (n size : Nat)
    (hpos : 0 < size) (hsum : n + size ≤ tierCMaxRequest n) :
    TierCHeapBudgetPost h n [] [size]
      (mallocngFreeBudget false n (mallocngAllocBudget true size (mallocngAllocBudget true n h.budget))) := by
  have hnz : size ≠ 0 := by omega
  have hc : tierCBlockCount [size] = 1 := by simp [tierCBlockCount, hnz]
  have hk : tierCBlockCost [size] = max size VerifiedLibraries.Mallocng.MallocngMinBlockCost := by simp [tierCBlockCost, hnz]
  simp only [TierCHeapBudgetPost, hc, hk,
    show tierCBlockCount [] = 0 from rfl, show tierCBlockCost [] = 0 from rfl,
    List.filter_nil, List.length_nil, List.map_nil, List.sum_nil,
    List.filter_cons, bne_iff_ne, hnz, ↓reduceIte, List.length_cons, List.map_cons,
    List.sum_cons, Nat.add_zero, Nat.zero_le, Nat.sub_zero, true_and,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq,
    mallocngFreeBudget, mallocngAllocBudget, Bool.false_eq_true]
  unfold tierCPeakCount tierCPeakCost tierCAddedCost tierCAddedCount tierCMaxRequest at *
  simp only [VerifiedLibraries.Mallocng.MallocngMinBlockCost]
  omega

/-- The historical peaks after the real temporary-copy allocation fit the
unchanged reviewed envelope, before the output is allocated. -/
theorem tierCVecU64_encode_copy_peaks (h : HeapContext) (n : Nat) :
    (mallocngAllocBudget true n h.budget).peakCost ≤ tierCPeakCost h n ∧
      (mallocngAllocBudget true n h.budget).peakCount ≤ tierCPeakCount h n := by
  unfold mallocngAllocBudget tierCPeakCost tierCPeakCount tierCAddedCost tierCAddedCount tierCMaxRequest
  simp only [↓reduceIte, VerifiedLibraries.Mallocng.MallocngMinBlockCost]
  omega

end CaseStudies.AlloyRlp.Proofs
