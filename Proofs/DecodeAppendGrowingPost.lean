module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperGrowing

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 12000000
set_option Elab.async false

theorem appendAllocator_postEnv_base_match (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sf : State) :
    MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (heapMallocngAddrs mpl)
      tp brkStart b ivs s0 sf =
    MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)))
      tp brkStart b ivs s0 sf := by
  unfold MallocngPostEnv
  simp only [appendAllocator_env_base_match]

/-- Every normal growing-wrapper result reissues every clause of the exact
reviewed append postcondition, including exact capacity and historical peaks. -/
theorem append_growing_post [RlpTierCHeapPlaced] (ctx : HeapContext) (m : CallMemory)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (header : Header) (off : Nat) (s0 sf : State) (Q : SepProp)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hroom : old.length ≤ capacity)
    (hcount : tierCBlockCount [8 * capacity] ≤ ctx.budget.liveCount)
    (hcost : tierCBlockCost [8 * capacity] ≤ ctx.budget.liveCost) (hsp : s0.sp = m.sp)
    (hp : appendWrapperGrowingPost {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      s0 m.input m.output data capacity old.length (off + header.payloadLength)
      ((old.map BitVec.toNat).map wordLE).flatten bytes ctx.budget ctx.dynamicIvs
      (appendUIntItems ((bytes.drop off).take header.payloadLength).length
        ((bytes.drop off).take header.payloadLength)) sf Q) :
    Q ∗ memRegion (m.sp - 8192#64) 6848 ∗ appendDataRest tchMpl ⊢
      (tierCAppendSpec tchMpl {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
        bytes old data capacity oldConsumed oldError).post m s0 sf := by
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  let wire := (bytes.drop off).take header.payloadLength
  let r := appendUIntItems wire.length wire
  let cap := appendCapacityAfter capacity old.length r.values.length
  let budget := appendBudgetAfter capacity old.length ctx.budget r.values.length
  have hh := decodeHeader_bounds bytes header off ho
  have hwire : wire.length ≤ bytes.length := by simp only [wire, List.length_take, List.length_drop]; omega
  have hlen := (appendUIntItems_length wire.length wire).1
  change r.values.length ≤ wire.length at hlen
  have hmodel : decodeAppendU64 (old.map BitVec.toNat) bytes =
      ⟨old.map BitVec.toNat ++ r.values, if r.error = 0 then off + header.payloadLength else 0, r.error⟩ := by
    simp only [decodeAppendU64, decodeBytesList, decodeBytes, ho, hl, Except.mapError, Except.bind,
      Bind.bind, show (true != true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hcap : cap = tierCVecCapacity 4 capacity (old.length + r.values.length) :=
    appendCapacityAfter_spec capacity old.length r.values.length hroom
  have hreq : 8 * cap ≤ tierCMaxRequest (bytes.length + 8 * capacity) := by
    rw [hcap]
    exact append_capacity_request_bound capacity bytes.length (old.length + r.values.length) (by omega)
  have hinv := appendBudgetInvariant_after h (bytes.length + 8 * capacity) capacity
    (appendLoopCapacityBound capacity bytes.length) capacity old.length r.values.length ctx.budget
    (appendBudgetInvariant_initial h (bytes.length + 8 * capacity) capacity hcount hcost)
    (by unfold appendLoopCapacityBound; omega)
    (by unfold appendLoopCapacityBound; omega) hroom (appendLoopCapacityBound_request capacity bytes.length)
  have hbudget : TierCHeapBudgetPost h (bytes.length + 8 * capacity) [8 * capacity] [8 * cap] budget :=
    appendBudgetInvariant_post h (bytes.length + 8 * capacity) capacity cap budget hinv hreq
  rcases hp with ⟨⟨hret, hspf, hcs, hproc⟩, hQ⟩
  apply Entails.trans (sepConj_mono_left hQ)
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_elim
  intro data'
  conv =>
    lhs
    rw [sepConj_assoc]
  apply Entails.pure_left
  intro hretain
  have hfacts : cap = tierCVecCapacity 4 capacity (old.length + r.values.length) ∧
      capacity ≤ cap ∧ (capacity < old.length + r.values.length → capacity < cap) ∧
      (old.length + r.values.length ≤ capacity → data' = data ∧ cap = capacity) ∧
      TierCHeapBudgetPost h (bytes.length + 8 * capacity) [8 * capacity] [8 * cap] budget := by
    refine ⟨hcap, ?_, ?_, ?_, hbudget⟩
    · rw [hcap]; exact tierCVecCapacity_ge_initial 4 capacity _
    · have hr := tierCVecCapacity_room 4 capacity (old.length + r.values.length) (by decide)
      rw [← hcap] at hr
      omega
    · intro hh
      exact ⟨hretain hh, by rw [hcap]; exact tierCVecCapacity_of_le 4 capacity _ hh⟩
  dsimp only [tierCAppendSpec, tierCHeapCallSpec]
  rw [hmodel]
  apply Entails.sepExists_right budget
  apply Entails.pure_right ⟨hret, hproc⟩
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_right data'
  apply Entails.sepExists_right cap
  simp only [List.length_append, List.length_map, List.map_append, List.flatten_append]
  simp only [sepConj_assoc]
  change _ ⊢ inputBytes m.input bytes ∗
    pointsToBytes m.output ((appendRecord data'.toNat cap
      ⟨old.map BitVec.toNat ++ r.values, if r.error = 0 then off + header.payloadLength else 0, r.error⟩).map UInt8.toBitVec) ∗
    tierCOwnedVec h data' 8 8 (old.length + r.values.length) cap
      (((old.map BitVec.toNat).map wordLE).flatten ++ (r.values.map wordLE).flatten) ∗
    ⌜cap = tierCVecCapacity 4 capacity (old.length + r.values.length) ∧ capacity ≤ cap ∧
      (capacity < old.length + r.values.length → capacity < cap) ∧
      (old.length + r.values.length ≤ capacity → data' = data ∧ cap = capacity) ∧
      TierCHeapBudgetPost h (bytes.length + 8 * capacity) [8 * capacity] [8 * cap] budget⌝ ∗
    memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗ tierCHeapLibraryData tchMpl ∗
    MallocngPostEnv h.iface h.γ (heapMallocngAddrs tchMpl) h.tp h.brkStart budget h.dynamicIvs s0 sf
  rw [pure_sepConj_of_true hfacts, append_record, append_heap_data]
  simp only [List.length_append, List.length_map]
  rw [show heapScratchBytes = 8192 from rfl, memRegion_split_sub m.sp 8192 6848 1344,
    appendAllocator_postEnv_base_match]
  dsimp only [appendWrapperGrowingPost, h, r, wire, cap, budget] at *
  simp only [hsp]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
