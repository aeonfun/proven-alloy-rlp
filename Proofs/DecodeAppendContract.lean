module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendModel
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem tierCBlockCount_singleton_le (request : Nat) : tierCBlockCount [request] ≤ 1 := by
  by_cases hz : request = 0 <;> simp [tierCBlockCount, hz]

/-- Reissuing the same allocation leaves both live accounting and historical
peaks unchanged, including for a zero-capacity dangling vector. -/
theorem appendBudgetPost_unchanged (h : HeapContext) (wireLength capacity : Nat)
    (hc : tierCBlockCount [8 * capacity] ≤ h.budget.liveCount)
    (hcost : tierCBlockCost [8 * capacity] ≤ h.budget.liveCost) :
    TierCHeapBudgetPost h (wireLength + 8 * capacity) [8 * capacity] [8 * capacity]
      h.budget := by
  refine ⟨hc, hcost, by omega, by omega, Nat.le_refl _, Nat.le_max_left _ _,
    Nat.le_refl _, Nat.le_max_left _ _, ?_, ?_, ?_⟩
  · have hs := tierCBlockCount_singleton_le (8 * capacity)
    unfold tierCAddedCount
    omega
  · simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    unfold tierCMaxRequest
    omega
  · intro request hm
    have he : request = 8 * capacity := List.mem_singleton.mp hm
    subst request
    unfold tierCMaxRequest
    omega

/-- Discharge every reviewed postcondition clause when no value is appended.
The caller's allocation token and all spare bytes are retained verbatim;
entry consumed/error words place no restriction on the output. -/
theorem append_no_growth_post (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (s0 sf : State)
    (hvalues : (decodeAppendU64 (old.map BitVec.toNat) bytes).values = old.map BitVec.toNat)
    (hroom : old.length ≤ capacity)
    (hc : tierCBlockCount [8 * capacity] ≤ h.budget.liveCount)
    (hcost : tierCBlockCost [8 * capacity] ≤ h.budget.liveCost)
    (hret : sf.readReg64 .x0 = BitVec.ofNat 64 (decodeAppendU64 (old.map BitVec.toNat) bytes).error)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    (inputBytes m.input bytes ∗
      pointsToBytes m.output ((appendRecord data.toNat capacity
        (decodeAppendU64 (old.map BitVec.toNat) bytes)).map UInt8.toBitVec) ∗
      tierCOwnedVec h data 8 8 old.length capacity ((old.map BitVec.toNat).map wordLE).flatten ∗
      memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
      tierCHeapLibraryData mpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart h.budget h.dynamicIvs s0) ⊢
    (tierCAppendSpec mpl h bytes old data capacity oldConsumed oldError).post m s0 sf := by
  dsimp only [tierCAppendSpec, tierCHeapCallSpec]
  refine Entails.sepExists_right h.budget (Entails.pure_right ⟨hret, hproc⟩ ?_)
  conv =>
    lhs
    rw [← sepConj_assoc, ← sepConj_assoc]
  apply sepConj_mono
  · refine Entails.sepExists_right data (Entails.sepExists_right capacity ?_)
    have hbudget := appendBudgetPost_unchanged h bytes.length capacity hc hcost
    have hnot : ¬capacity < old.length := by omega
    simp only [hvalues, List.length_map, tierCVecCapacity_of_le 4 capacity old.length hroom,
      Nat.le_refl, hnot, false_implies, implies_true, hbudget, true_and,
      pure_true, sepConj_emp]
    sep_entail
  · exact sepConj_mono_right (sepConj_mono_right
      (heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm))

end CaseStudies.AlloyRlp.Proofs
