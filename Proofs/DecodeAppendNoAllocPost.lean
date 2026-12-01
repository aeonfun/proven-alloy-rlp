module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Reissue every reviewed append postcondition when existing capacity suffices
for the maximal successful prefix, including errors after partial appends. -/
theorem append_noalloc_post (h : HeapContext) (mpl : Obj.MultiPlacement) (m : CallMemory)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (s0 sf : State)
    (hroom : (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length ≤ capacity)
    (hc : tierCBlockCount [8 * capacity] ≤ h.budget.liveCount)
    (hcost : tierCBlockCost [8 * capacity] ≤ h.budget.liveCost)
    (hret : sf.readReg64 .x0 = BitVec.ofNat 64 (decodeAppendU64 (old.map BitVec.toNat) bytes).error)
    (hproc : MallocngProcPreserved s0 sf) (hbrk : sf.brk = s0.brk)
    (hperm : sf.mem.perm = s0.mem.perm) :
    (inputBytes m.input bytes ∗
      pointsToBytes m.output ((appendRecord data.toNat capacity
        (decodeAppendU64 (old.map BitVec.toNat) bytes)).map UInt8.toBitVec) ∗
      tierCOwnedVec h data 8 8 (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length capacity
        ((decodeAppendU64 (old.map BitVec.toNat) bytes).values.map wordLE).flatten ∗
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
    have hnot : ¬capacity < (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length := by omega
    simp only [List.length_map, tierCVecCapacity_of_le 4 capacity
      (decodeAppendU64 (old.map BitVec.toNat) bytes).values.length hroom,
      Nat.le_refl, hnot, false_implies, implies_true, hbudget, true_and,
      pure_true, sepConj_emp]
    sep_entail
  · exact sepConj_mono_right (sepConj_mono_right
      (heap_postEnv_of_unchanged h mpl hproc.2.2.1 hbrk hproc.2.2.2.1 hperm))

end CaseStudies.AlloyRlp.Proofs
