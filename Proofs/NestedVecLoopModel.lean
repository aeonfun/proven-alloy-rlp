module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The outer growth budget depends on the occupied count, not descriptor
contents or the addresses chosen by the real allocator. -/
def nestedVecPushBudget (capacity used : Nat) (b : MallocngBudget) : MallocngBudget :=
  if used < capacity then b else
    if capacity = 0 then mallocngAllocBudget true 96 b else
      mallocngReallocBudget true (some (24 * capacity, [])) (24 * max (2 * capacity) 4) b

theorem nestedVecNextBudget_push (capacity : Nat)
    (children : List (List UInt8 × TierCAllocation)) (b : MallocngBudget) :
    nestedVecNextBudget capacity children b = nestedVecPushBudget capacity children.length b := by
  unfold nestedVecNextBudget nestedVecPushBudget nestedOuterGrowBudget
  split <;> rfl

/-- Exact interleaved history: decode the child with all real byte-vector
allocations, then grow the outer vector if its next descriptor needs room. -/
def nestedVecRunBudget (used : Nat) (values : List (List UInt8))
    (b : MallocngBudget) : MallocngBudget :=
  match values with
  | [] => b
  | value :: rest => nestedVecRunBudget (used + 1) rest
      (nestedVecPushBudget (tierCVecCapacity 4 0 used) used (nestedChildRunBudget 0 [] value b))

/-- Internal reachable stock OOM, with the actual request and peak retained.
This does not add an outcome to the reviewed total-return contract. -/
def NestedVecLoopOom [RlpTierCHeapPlaced] (s0 sf : State) : Prop :=
  ∃ request peak : Nat, NestedOuterGrowthOom request peak s0 sf

theorem nestedVecLoopOom_prefix [RlpTierCHeapPlaced]
    {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sm) (ho : NestedVecLoopOom sm sf) : NestedVecLoopOom s0 sf := by
  rcases ho with ⟨request, peak, ho⟩
  exact ⟨request, peak, nestedOuterGrowthOom_prefix hn hs he ho⟩

theorem nestedVecLoopStable_trans {s0 sm sf : State}
    (hm : nestedVecLoopStable s0 sm) (hf : nestedVecLoopStable sm sf) :
    nestedVecLoopStable s0 sf := by
  unfold nestedVecLoopStable MallocngProcPreserved at *
  simp_all

/-- A successful child always consumes a positive, bounded input prefix. -/
theorem nestedVec_child_progress (bytes values : List UInt8) (consumed : Nat)
    (ho : decodeVecU8 bytes = .ok (values, consumed)) :
    0 < consumed ∧ consumed ≤ bytes.length := by
  obtain ⟨header, off, hh, _, hused, _⟩ := nestedChild_decode_success_cases bytes values consumed ho
  simpa only [hused] using heap_header_progress bytes header off hh

/-- Decompose the independent reviewed item model without assuming any
canonical input representation or restricting the number of children. -/
theorem nestedVec_items_cons (fuel : Nat) (bytes : List UInt8) (values : List (List UInt8))
    (hne : bytes ≠ []) (ho : decodeVecU8Items (fuel + 1) bytes = .ok values) :
    ∃ value consumed rest, decodeVecU8 bytes = .ok (value, consumed) ∧
      decodeVecU8Items fuel (bytes.drop consumed) = .ok rest ∧ values = value :: rest := by
  cases bytes with
  | nil => exact False.elim (hne rfl)
  | cons first tail =>
    cases hc : decodeVecU8 (first :: tail) with
    | error e => simp [decodeVecU8Items, hc, Except.bind, Bind.bind] at ho
    | ok pair =>
      obtain ⟨value, consumed⟩ := pair
      cases hr : decodeVecU8Items fuel ((first :: tail).drop consumed) with
      | error e => simp [decodeVecU8Items, hc, hr, Except.bind, Bind.bind] at ho
      | ok rest =>
        refine ⟨value, consumed, rest, rfl, hr, ?_⟩
        simpa [decodeVecU8Items, hc, hr, Except.bind, Bind.bind] using ho.symm

theorem nestedVec_input_split (p : BitVec 64) (bytes : List UInt8) (consumed : Nat)
    (hc : consumed ≤ bytes.length) :
    inputBytes p bytes = inputBytes p (bytes.take consumed) ∗
      inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) := by
  calc
    inputBytes p bytes = inputBytes p (bytes.take consumed ++ bytes.drop consumed) :=
      congrArg (inputBytes p) (List.take_append_drop consumed bytes).symm
    _ = _ := by simp only [inputBytes, List.map_append, pointsToBytesRO_append,
      List.length_map, List.length_take, Nat.min_eq_left hc]

end CaseStudies.AlloyRlp.Proofs
