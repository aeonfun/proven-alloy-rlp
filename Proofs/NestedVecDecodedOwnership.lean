module

public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowAll
public import CaseStudies.AlloyRlp.Proofs.NestedVecPermuteModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LoopCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- An actual decoded Rust row and the child's complete grown allocation.
The capacity is independent of the initialized length; all spare bytes stay owned. -/
def nestedDecodedChild (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) (values : List UInt8) (a : TierCAllocation) : SepProp :=
  ((record ↦₆₄ BitVec.ofNat 64 a.capacity) ∗ ((record + 8#64) ↦₆₄ a.data) ∗
    ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)) ∗
    nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec)

/-- Decoded children before the actual in-place map/collect or error cleanup. -/
def nestedDecodedChildren (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) : List (List UInt8 × TierCAllocation) → SepProp
  | [] => emp
  | (values, a) :: rest => nestedDecodedChild J γ record values a ∗
      nestedDecodedChildren J γ (record + 24#64) rest

/-- The exact sequence of capacity-sized frees, skipping zero-capacity rows. -/
def nestedDecodedNextFreeBudget (capacity : Nat) (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then b else mallocngFreeBudget false capacity b

def nestedDecodedFreeBudget : List (List UInt8 × TierCAllocation) → MallocngBudget → MallocngBudget
  | [], b => b
  | (_, a) :: rest, b => nestedDecodedFreeBudget rest (nestedDecodedNextFreeBudget a.capacity b)

theorem nestedDecoded_record_forget (record data : BitVec 64) (capacity length : Nat) :
    (record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data) ∗
      ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length) ⊢ memRegion record 24 := by
  rw [memRegion_split record 8 16 (by decide), memRegion_split (record + 8#64) 8 8 (by decide),
    show record + 8#64 + 8#64 = record + 16#64 by bv_arith]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))

/-- Separate exact Rust descriptor rows from every initialized child allocation,
so the proved real in-place permutation can run with all children framed. -/
theorem nestedDecodedChildren_rows (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) (children : List (List UInt8 × TierCAllocation)) :
    nestedDecodedChildren J γ record children =
      nestedVecRustRows record (nestedVecRowsOf (children.map Prod.fst) (children.map Prod.snd)) ∗
      Obj.sepAll (children.map fun (values, a) =>
        nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec)) := by
  induction children generalizing record with
  | nil => simp [nestedDecodedChildren, nestedVecRowsOf, nestedVecRustRows, sepAll]
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    simp only [nestedDecodedChildren, nestedDecodedChild, ih, List.map_cons,
      List.zip_cons_cons, nestedVecRowsOf, nestedVecRustRows, sepAll_cons]
    apply Entails.antisymm <;> sep_entail

end CaseStudies.AlloyRlp.Proofs
