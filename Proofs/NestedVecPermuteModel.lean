module

public import CaseStudies.AlloyRlp.Proofs.NestedVecPermute

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Exact metadata rows produced by arbitrary decoded child allocations. -/
def nestedVecRowsOf (values : List (List UInt8)) (allocs : List TierCAllocation) :
    List (BitVec 64 × BitVec 64 × BitVec 64) :=
  (values.zip allocs).map fun (v, a) =>
    (BitVec.ofNat 64 a.capacity, a.data, BitVec.ofNat 64 v.length)

/-- The SIMD loop's output assertion is exactly the reviewed stable C array.
No child bytes, allocation tokens or capacity facts are added by this bridge. -/
theorem nestedVecOwnedRows_reviewed (record : BitVec 64)
    (values : List (List UInt8)) (allocs : List TierCAllocation) :
    nestedVecOwnedRows record (nestedVecRowsOf values allocs) =
      pointsToBytes record ((tierCNestedRecords values allocs).map UInt8.toBitVec) := by
  induction values generalizing record allocs with
  | nil => simp [nestedVecRowsOf, nestedVecOwnedRows, tierCNestedRecords]
  | cons v vs ih =>
    cases allocs with
    | nil => simp [nestedVecRowsOf, nestedVecOwnedRows, tierCNestedRecords]
    | cons a rest =>
      simp only [nestedVecRowsOf, List.zip_cons_cons, List.map_cons,
        nestedVecOwnedRows, tierCNestedRecords, List.flatten_cons]
      have hi := ih (record + 24#64) rest
      simp only [nestedVecRowsOf, tierCNestedRecords] at hi
      rw [hi]
      simp only [List.map_append, pointsToBytes_append, List.length_map,
        List.length_append, wordLE_length, wordLE_bytes, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, unpack64_length, ← pointsTo64_eq_pointsToBytes]
      have h16 : record + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = record + 16#64 := by bv_arith
      have h24 : record + BitVec.ofNat 64 (8 + 8 + 8) = record + 24#64 := by rfl
      have h24' : record + BitVec.ofNat 64 (8 + 8) + BitVec.ofNat 64 8 = record + 24#64 := by bv_arith
      simp only [h16, h24, h24']
      apply Entails.antisymm <;> sep_entail

end CaseStudies.AlloyRlp.Proofs
