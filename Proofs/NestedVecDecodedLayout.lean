module

public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodedOwnership
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDispatch
public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorGrowAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Exact initialized Rust descriptor bytes retained across actual realloc. -/
def nestedDecodedRustBytes (children : List (List UInt8 × TierCAllocation)) : List (BitVec 8) :=
  (children.map fun (values, a) => unpack64 (BitVec.ofNat 64 a.capacity) ++
    unpack64 a.data ++ unpack64 (BitVec.ofNat 64 values.length)).flatten

def nestedDecodedTokens (J : MallocngIface) (γ : GhostName)
    (children : List (List UInt8 × TierCAllocation)) : SepProp :=
  Obj.sepAll (children.map fun (values, a) =>
    nestedChildGrowOld J γ a.data a.capacity (values.map UInt8.toBitVec))

theorem nestedDecodedRustBytes_length (children : List (List UInt8 × TierCAllocation)) :
    (nestedDecodedRustBytes children).length = 24 * children.length := by
  induction children with
  | nil => simp [nestedDecodedRustBytes]
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    simp only [nestedDecodedRustBytes, List.map_cons, List.flatten_cons,
      List.length_append, unpack64_length, List.length_cons] at ih ⊢
    omega

theorem nestedDecodedRustBytes_cons (values : List UInt8) (a : TierCAllocation)
    (rest : List (List UInt8 × TierCAllocation)) :
    nestedDecodedRustBytes ((values, a) :: rest) = unpack64 (BitVec.ofNat 64 a.capacity) ++
      unpack64 a.data ++ unpack64 (BitVec.ofNat 64 values.length) ++ nestedDecodedRustBytes rest := by
  simp [nestedDecodedRustBytes, List.append_assoc]

theorem nestedVecRustRows_bytes (record : BitVec 64)
    (children : List (List UInt8 × TierCAllocation)) :
    nestedVecRustRows record (nestedVecRowsOf (children.map Prod.fst) (children.map Prod.snd)) =
      pointsToBytes record (nestedDecodedRustBytes children) := by
  induction children generalizing record with
  | nil => simp [nestedVecRowsOf, nestedVecRustRows, nestedDecodedRustBytes]
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    simp only [List.map_cons, nestedVecRowsOf, List.zip_cons_cons, List.map_cons,
      nestedVecRustRows, nestedDecodedRustBytes_cons]
    have hi := ih (record + 24#64)
    simp only [nestedVecRowsOf] at hi
    rw [hi]
    simp only [pointsToBytes_append, List.length_append, unpack64_length,
      ← pointsTo64_eq_pointsToBytes]
    have h16 : record + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = record + 16#64 := by bv_arith
    have h24 : record + BitVec.ofNat 64 (8 + 8 + 8) = record + 24#64 := by rfl
    have h24' : record + BitVec.ofNat 64 (8 + 8) + BitVec.ofNat 64 8 = record + 24#64 := by bv_arith
    simp only [h16, h24, h24']
    apply Entails.antisymm <;> sep_entail

/-- The interleaved row/child ownership is exactly initialized outer bytes
plus separately framed child allocations; no ownership is discarded. -/
theorem nestedDecodedChildren_bytes (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) (children : List (List UInt8 × TierCAllocation)) :
    nestedDecodedChildren J γ record children =
      pointsToBytes record (nestedDecodedRustBytes children) ∗ nestedDecodedTokens J γ children := by
  rw [nestedDecodedChildren_rows, nestedVecRustRows_bytes]
  rfl

/-- Exact ownership bridge for the real allocator: the entire initialized
outer descriptor prefix is preserved by realloc, and all children stay framed. -/
theorem nestedDecodedOuter_growth (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) (children : List (List UInt8 × TierCAllocation)) (capacity : Nat)
    (hfit : children.length ≤ capacity) :
    nestedDecodedChildren J γ record children ∗ nestedDecodedOuter J γ record capacity children.length =
      nestedOuterGrowOld J γ record capacity (nestedDecodedRustBytes children) ∗
        nestedDecodedTokens J γ children := by
  by_cases hc : capacity = 0
  · subst capacity
    have he : children = [] := List.length_eq_zero_iff.mp (by omega)
    subst children
    simp [nestedDecodedChildren, nestedDecodedOuter, nestedOuterGrowOld, nestedDecodedTokens, sepAll]
  · rw [nestedDecodedChildren_bytes]
    have hle : 24 * children.length ≤ 24 * capacity := by omega
    simp only [nestedDecodedOuter, nestedOuterGrowOld, hc, ↓reduceIte, MallocngInitBlock,
      nestedDecodedRustBytes_length, hle, and_true]
    apply Entails.antisymm <;> sep_entail

/-- Exact row/child separation when the actual loop appends a decoded child. -/
theorem nestedDecodedChildren_append (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) (before after : List (List UInt8 × TierCAllocation)) :
    nestedDecodedChildren J γ record (before ++ after) =
      nestedDecodedChildren J γ record before ∗
        nestedDecodedChildren J γ (record + BitVec.ofNat 64 (24 * before.length)) after := by
  induction before generalizing record with
  | nil => simp [nestedDecodedChildren]
  | cons child rest ih =>
    obtain ⟨values, a⟩ := child
    simp only [List.cons_append, nestedDecodedChildren, ih, List.length_cons]
    have hp : record + 24#64 + BitVec.ofNat 64 (24 * rest.length) =
        record + BitVec.ofNat 64 (24 * (rest.length + 1)) := by bv_arith
    rw [hp, sepConj_assoc]

end CaseStudies.AlloyRlp.Proofs
