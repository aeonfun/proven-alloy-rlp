module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Loop
public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Exact initialized little-endian words, independent of wire-byte lengths. -/
def tierCU64AppendValueBytes (values : List Nat) : List (BitVec 8) :=
  (values.map fun value => unpack64 (BitVec.ofNat 64 value)).flatten

@[simp] theorem tierCU64AppendValueBytes_nil : tierCU64AppendValueBytes [] = [] := rfl
@[simp] theorem tierCU64AppendValueBytes_cons (value : Nat) (rest : List Nat) :
    tierCU64AppendValueBytes (value :: rest) = unpack64 (BitVec.ofNat 64 value) ++ tierCU64AppendValueBytes rest := rfl

theorem tierCU64AppendValueBytes_length (values : List Nat) :
    (tierCU64AppendValueBytes values).length = 8 * values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [ih]; omega

/-- Exact successful allocator history of the real push loop. -/
def tierCU64AppendRunBudget (used : Nat) (bytes : List (BitVec 8))
    (values : List Nat) (b : MallocngBudget) : MallocngBudget :=
  match values with
  | [] => b
  | value :: rest => tierCU64AppendRunBudget (used + 1)
      (bytes ++ unpack64 (BitVec.ofNat 64 value)) rest
      (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bytes b)

theorem tierCU64AppendNextCapacity_reviewed (used : Nat) :
    tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used = tierCVecCapacity 4 0 (used + 1) := by
  simp only [tierCU64AppendNextCapacity, tierCVecCapacity, Nat.max_comm]

def TierCU64AppendLoopOom [RlpTierCHeapPlaced] (s0 sf : State) : Prop :=
  ∃ request peak : Nat, NestedOuterGrowthOom request peak s0 sf

theorem tierCU64AppendLoopOom_prefix [RlpTierCHeapPlaced] {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sm) (ho : TierCU64AppendLoopOom sm sf) : TierCU64AppendLoopOom s0 sf := by
  rcases ho with ⟨request, peak, ho⟩
  exact ⟨request, peak, nestedOuterGrowthOom_prefix hn hs he ho⟩

/-- Decompose only the independent reviewed model; no canonical wire-shape
premise is introduced into the machine proof. -/
theorem tierCU64Append_items_cons (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (hne : bytes ≠ []) (ho : decodeUIntItems 8 (fuel + 1) bytes = .ok values) :
    ∃ value consumed rest, decodeUInt 8 bytes = .ok (value, consumed) ∧
      decodeUIntItems 8 fuel (bytes.drop consumed) = .ok rest ∧ values = value :: rest := by
  cases bytes with
  | nil => exact False.elim (hne rfl)
  | cons first tail =>
    cases hc : decodeUInt 8 (first :: tail) with
    | error e => simp [decodeUIntItems, hc, Except.bind, Bind.bind] at ho
    | ok pair =>
      obtain ⟨value, consumed⟩ := pair
      cases hr : decodeUIntItems 8 fuel ((first :: tail).drop consumed) with
      | error e => simp [decodeUIntItems, hc, hr, Except.bind, Bind.bind] at ho
      | ok rest =>
        refine ⟨value, consumed, rest, rfl, hr, ?_⟩
        simpa [decodeUIntItems, hc, hr, Except.bind, Bind.bind] using ho.symm

end CaseStudies.AlloyRlp.Proofs
