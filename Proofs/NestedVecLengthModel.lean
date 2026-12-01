module

public import CaseStudies.AlloyRlp.Proofs.ListModel
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Sum of full canonical integer encodings inside a Vec<u8> list. -/
def byteListPayloadLength (values : List UInt8) : Nat :=
  (values.map fun b => u64Length b.toNat).sum

@[simp] theorem byteListPayloadLength_nil : byteListPayloadLength [] = 0 := rfl
@[simp] theorem byteListPayloadLength_cons (b : UInt8) (bs : List UInt8) :
    byteListPayloadLength (b :: bs) = u64Length b.toNat + byteListPayloadLength bs := rfl

theorem u8_integer_length (b : UInt8) :
    u64Length b.toNat = if b.toNat < 128 then 1 else 2 := by
  by_cases hs : b.toNat < 128
  · simp only [hs, ↓reduceIte, u64Length_short _ hs]
  · have hn : (BitVec.ofNat 64 b.toNat).toNat = b.toNat := by
      have hb := b.toBitVec.isLt
      simp only [UInt8.toNat] at *
      bv_arith
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hlog : b.toNat.log2 < 8 := (Nat.log2_lt (by omega)).2 hb
    have hl := u64Length_long (BitVec.ofNat 64 b.toNat) (by omega)
    rw [hn] at hl
    simp only [hs, ↓reduceIte]
    omega

theorem byteListPayloadLength_bounds (values : List UInt8) :
    values.length ≤ byteListPayloadLength values ∧
      byteListPayloadLength values ≤ 2 * values.length := by
  induction values with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, byteListPayloadLength_cons, u8_integer_length]
    split <;> omega

theorem encodeVecU8_length (values : List UInt8) :
    (encodeVecU8 values).length =
      headerLength ⟨true, byteListPayloadLength values⟩ + byteListPayloadLength values := by
  have hl : (values.map fun b => encodeUInt b.toNat).flatten.length =
      byteListPayloadLength values := by
    induction values with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, ih,
        byteListPayloadLength_cons, u64Length, encodeU64]
  simp only [encodeVecU8, List.length_append, hl, headerLength]

/-- Sum of full child-list encodings, independently tied to the reviewed model. -/
def nestedListPayloadLength (values : List (List UInt8)) : Nat :=
  (values.map fun bs => (encodeVecU8 bs).length).sum

@[simp] theorem nestedListPayloadLength_nil : nestedListPayloadLength [] = 0 := rfl
@[simp] theorem nestedListPayloadLength_cons (bs : List UInt8) (rest : List (List UInt8)) :
    nestedListPayloadLength (bs :: rest) =
      headerLength ⟨true, byteListPayloadLength bs⟩ + byteListPayloadLength bs +
        nestedListPayloadLength rest := by
  simp only [nestedListPayloadLength, List.map_cons, List.sum_cons, encodeVecU8_length]

theorem encodeVecVecU8_length (values : List (List UInt8)) :
    (encodeVecVecU8Result values).length =
      headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values := by
  have hl : (values.map encodeVecU8).flatten.length = nestedListPayloadLength values := by
    simp only [List.length_flatten, nestedListPayloadLength, List.map_map, Function.comp_def]
  simp only [encodeVecVecU8Result, heapByteResult, encodeVecVecU8,
    List.length_append, hl, headerLength]

/-- Each borrowed child contributes its exact byte length to the reviewed
input-size measure. No restriction on the values or descriptor pointers. -/
theorem nested_input_child_length (values : List (List UInt8)) (bs : List UInt8)
    (hmem : bs ∈ values) : bs.length ≤ (values.map List.length).sum := by
  induction values with
  | nil => simp at hmem
  | cons head rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · omega
    · have ht := ih htail; omega

theorem encodeVecU8_length_bound (values : List UInt8) (hb : 2 * values.length < 2^64) :
    (encodeVecU8 values).length ≤ 9 + 2 * values.length := by
  have hpay := byteListPayloadLength_bounds values
  have hp : byteListPayloadLength values < 2^64 := by omega
  have hn : (BitVec.ofNat 64 (byteListPayloadLength values)).toNat = byteListPayloadLength values := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
  have hh := headerLength_bounds true (BitVec.ofNat 64 (byteListPayloadLength values))
  rw [hn] at hh
  rw [encodeVecU8_length]
  omega

theorem nestedListPayloadLength_bound (values : List (List UInt8))
    (hb : ∀ bs ∈ values, 2 * bs.length < 2^64) :
    nestedListPayloadLength values ≤ 9 * values.length + 2 * (values.map List.length).sum := by
  induction values with
  | nil => simp
  | cons bs rest ih =>
    have hbs := encodeVecU8_length_bound bs (hb bs (by simp))
    have ht := ih (fun b hm => hb b (List.mem_cons_of_mem _ hm))
    change (encodeVecU8 bs).length + nestedListPayloadLength rest ≤ _
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The reviewed resource premise alone discharges all numeric bounds used by
the two actual nested-length loops, including the whole outer payload sum. -/
theorem nestedLength_resources (h : HeapContext) (values : List (List UInt8)) (s : State)
    (hfit : TierCHeapResourcesFit h (tierCNestedSize values) s) :
    24 * values.length < 2^64 ∧ nestedListPayloadLength values < 2^64 ∧
      ∀ bs ∈ values, bs.length < 2^64 ∧ byteListPayloadLength bs < 2^64 := by
  have hm := hfit.1
  change 64 * (16 * values.length + (values.map List.length).sum) + 256 ≤
    0x7fffffffffffeffe at hm
  have hchild : ∀ bs ∈ values, 2 * bs.length < 2^64 := by
    intro bs hmem
    have hl := nested_input_child_length values bs hmem
    omega
  have hsum := nestedListPayloadLength_bound values hchild
  refine ⟨by omega, by omega, ?_⟩
  intro bs hmem
  have hb := hchild bs hmem
  have hp := byteListPayloadLength_bounds bs
  omega

end CaseStudies.AlloyRlp.Proofs
