module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
import CaseStudies.AlloyRlp.Proofs.TierCRawResources
import CaseStudies.AlloyRlp.Proofs.ListModel
import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity
import CaseStudies.AlloyRlp.Proofs.TierCU64DecodeResources
import CaseStudies.AlloyRlp.Proofs.TierCWordEncodeResources
import CaseStudies.AlloyRlp.Proofs.TierCNestedEncodeResources
import CaseStudies.AlloyRlp.Proofs.TierCNestedDecodeResources

/-! The removed arbitrary-interface targets are retained in Testing/StaleTierCHeapTargets.lean.
They were never types of public theorems, so no implication to those draft
statements is claimed. The implications below instead use the exact public
Props and the same guarded concrete allocator premise for each previous resource
contract. All precondition comparisons are proved for every state. No result,
ownership, budget postcondition or allowed outcome changes in this cleanup.

The default `tierCHeapCallSpec` is definitionally unchanged. The raw and word-length exports
supply a linear resource predicate; fresh decoders and append use the consumed item index.
The helper parameter itself does not change any default contract. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Generalizing internal funding indices preserves every old default resource
predicate definitionally. The other export contracts retain this same default. -/
theorem TierCProfileResourcesFit_default_strengthens (h : HeapContext) (n : Nat) (s : State) :
    TierCProfileResourcesFit h (tierCDefaultProfile n) s ↔ TierCHeapResourcesFit h n s :=
  Iff.rfl

/-- The fixed-count encoder profile admits every old caller, with identical
canonical output, transferred ownership, ABI and historical budget guarantees. -/
theorem EncodeVecU64Correct_strengthens : EncodeVecU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (values : List (BitVec 64)) (initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_u64"
        (fun mpl =>
          let bytes := (values.map fun v => wordLE v.toNat).flatten
          let result := encodeVecU64Result (values.map BitVec.toNat)
          tierCHeapCallSpec mpl h bytes.length 40
            (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length), (.x2, m.output)])
            (fun m => tierCBorrowDomain m.input (8 * values.length) 8 ∧ result.length < 2^63 ∧
              (false = false → initial.length = 40))
            (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
            (fun m budget => inputBytes m.input bytes ∗
              tierCFreshOutput h bytes.length 1 1 m.output result result.length budget) 0) := by
  intro hnew ctx hAlloc h values initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc values initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCEncodeWordsSpec, tierCHeapCallSpec, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append]
    apply Entails.pure_left
    intro hp
    have hfit : TierCHeapResourcesFit h (8 * values.length) s := by
      have hf := hp.2.2.2.2.2
      change TierCHeapResourcesFit h (u64Slice values).length s at hf
      rwa [Proofs.u64Slice_length] at hf
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCWordEncodeFundingResourcesFit_of_heap h values.length s hfit⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- The raw resource precondition is weaker than the old whole-input one.
The contravariant direction is intentional: every old caller is still covered. -/
theorem TierCRawResourcesFit_strengthens (h : HeapContext) (bytes : List UInt8) (s : State) :
    TierCHeapResourcesFit h bytes.length s →
      TierCRawResourcesFit h (decodeRawResult bytes).spans.length s :=
  Proofs.tierCRawResourcesFit_of_heap h _ _ s (Proofs.raw_spans_length_le bytes)

/-- Correctness under the new raw precondition implies the entire previous
contract. Postconditions and all three forbidden abnormal outcomes are identical. -/
theorem HeaderDecodeRawCorrect_strengthens : HeaderDecodeRawCorrect →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 56 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCRawOutput h bytes.length m.output (decodeRawResult bytes) budget)
          (decodeRawResult bytes).error) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr (TierCRawResourcesFit_strengthens h bytes s hp.2.2.2.2.2)⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- The length wrapper's single temporary allocation uses the same linear
resource profile. Correctness under it entails the previous whole-input spec. -/
theorem LengthVecU64Correct_strengthens : LengthVecU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ values : List (BitVec 64),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_u64"
        (fun mpl =>
          let bytes := (values.map fun v => wordLE v.toNat).flatten
          let result := encodeVecU64Result (values.map BitVec.toNat)
          tierCHeapCallSpec mpl h bytes.length 0
            (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)])
            (fun m => tierCBorrowDomain m.input (8 * values.length) 8 ∧ result.length < 2^63)
            (fun m => inputBytes m.input bytes)
            (fun m budget => inputBytes m.input bytes ∗
              ⌜TierCHeapBudgetPost h bytes.length [] [] budget⌝) result.length) := by
  intro hnew ctx hAlloc h values
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc values
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCEncodeWordsSpec, tierCHeapCallSpec, Bool.true_eq_false, ↓reduceIte,
      List.append_nil, sepConj_emp, false_implies, and_true]
    apply Entails.pure_left
    intro hp
    have hlen : values.length ≤ (values.map (fun v => wordLE v.toNat)).flatten.length := by
      have heq := Proofs.u64Slice_length values
      change _ ≤ (u64Slice values).length
      rw [heq]
      omega
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCRawResourcesFit_of_heap h _ _ s hlen hp.2.2.2.2.2⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- Funding the consumed outer item covers every caller of the old whole-slice
u64 decoder contract; its exact return and budget clauses are unchanged. -/
theorem TierCDecodeVecU64Correct_strengthens : TierCDecodeVecU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCFreshOutput h bytes.length 8 8 m.output (decodeVecU64Result bytes)
              (tierCVecCapacity 4 0 (decodeVecU64Result bytes).length) budget)
          (decodeVecU64Result bytes).error) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCFreshSpec, tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCU64DecodeFundingResourcesFit_of_heap h _ s
          (Proofs.tierCHeapResourcesFit_mono h _ _ s (Proofs.tierC_decode_size_le bytes) hp.2.2.2.2.2)⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- The nested decoder also charges only its outer list item, with identical
child ownership, output capacities and global budget postconditions. -/
theorem DecodeVecVecU8Correct_strengthens : DecodeVecVecU8Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCNestedOutput h bytes.length m.output (decodeVecVecU8Result bytes) budget)
          (decodeVecVecU8Result bytes).error) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr (Proofs.tierCNestedDecodeResourcesFit_of_heap h _ s
          (Proofs.tierCHeapResourcesFit_mono h _ _ s (Proofs.tierC_decode_size_le bytes) hp.2.2.2.2.2))⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- Append funds the consumed outer item plus the existing owned capacity.
Every old caller is admitted and the complete return postcondition is preserved. -/
theorem DecodeAppendU64Correct_strengthens : DecodeAppendU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface };
      ∀ (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
        (capacity : Nat) (oldConsumed oldError : BitVec 64),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
        (fun mpl =>
          let values := old.map BitVec.toNat
          let r := decodeAppendU64 values bytes
          let n := bytes.length + 8 * capacity
          tierCHeapCallSpec mpl h n 40 (decoderArgs bytes)
            (fun m => tierCBorrowDomain m.input bytes.length 1 ∧
              tierCBlockCount [8 * capacity] ≤ h.budget.liveCount ∧
              tierCBlockCost [8 * capacity] ≤ h.budget.liveCost)
            (fun m => inputBytes m.input bytes ∗
              pointsToBytes m.output ((appendRecord data.toNat capacity
                ⟨values, oldConsumed.toNat, oldError.toNat⟩).map UInt8.toBitVec) ∗
              tierCOwnedVec h data 8 8 values.length capacity (values.map wordLE).flatten)
            (fun m budget => ∃∗ newData : BitVec 64, ∃∗ newCapacity : Nat,
              inputBytes m.input bytes ∗
              pointsToBytes m.output ((appendRecord newData.toNat newCapacity r).map UInt8.toBitVec) ∗
              tierCOwnedVec h newData 8 8 r.values.length newCapacity (r.values.map wordLE).flatten ∗
              ⌜newCapacity = tierCVecCapacity 4 capacity r.values.length ∧
                capacity ≤ newCapacity ∧
                (capacity < r.values.length → capacity < newCapacity) ∧
                (r.values.length ≤ capacity → newData = data ∧ newCapacity = capacity) ∧
                TierCHeapBudgetPost h n [8 * capacity] [8 * newCapacity] budget⌝) r.error) := by
  intro hnew ctx hAlloc h bytes old data capacity oldConsumed oldError
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes old data capacity oldConsumed oldError
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCAppendSpec, tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr (Proofs.tierCU64DecodeFundingResourcesFit_of_heap h _ s
          (Proofs.tierCHeapResourcesFit_mono h _ _ s
          (Nat.add_le_add_right (Proofs.tierC_decode_size_le bytes) _) hp.2.2.2.2.2))⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- The count-refined encoder also strengthens the immediately preceding
fixed-count linear contract, whose postcondition is identical. -/
theorem EncodeVecU64Correct_profile_strengthens : EncodeVecU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (values : List (BitVec 64)) (initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_u64"
        (fun mpl =>
          let bytes := (values.map fun v => wordLE v.toNat).flatten
          let result := encodeVecU64Result (values.map BitVec.toNat)
          tierCHeapCallSpec mpl h bytes.length 40
            (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length), (.x2, m.output)])
            (fun m => tierCBorrowDomain m.input (8 * values.length) 8 ∧ result.length < 2^63 ∧
              (false = false → initial.length = 40))
            (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
            (fun m budget => inputBytes m.input bytes ∗
              tierCFreshOutput h bytes.length 1 1 m.output result result.length budget) 0
            (fun h _ => TierCProfileResourcesFit h (tierCWordEncodeProfile values.length))) := by
  intro hnew ctx hAlloc h values initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc values initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCEncodeWordsSpec, tierCHeapCallSpec, Bool.false_eq_true, ↓reduceIte,
      List.cons_append, List.nil_append]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCWordEncodeFundingResourcesFit_of_profile h values.length s hp.2.2.2.2.2⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


/-- The new decoder profile strengthens the preceding consumed-item contract,
including callers already admitted by suffix-independent accounting. -/
theorem TierCDecodeVecU64Correct_prefix_strengthens : TierCDecodeVecU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCFreshOutput h bytes.length 8 8 m.output (decodeVecU64Result bytes)
              (tierCVecCapacity 4 0 (decodeVecU64Result bytes).length) budget)
          (decodeVecU64Result bytes).error
          (fun h _ => TierCHeapResourcesFit h (tierCDecodeSize bytes))) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCFreshSpec, tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCU64DecodeFundingResourcesFit_of_heap h _ s
          hp.2.2.2.2.2⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


/-- Linear append funding strengthens the preceding consumed-item contract. -/
theorem DecodeAppendU64Correct_prefix_strengthens : DecodeAppendU64Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface };
      ∀ (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
        (capacity : Nat) (oldConsumed oldError : BitVec 64),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
        (fun mpl =>
          let values := old.map BitVec.toNat
          let r := decodeAppendU64 values bytes
          let n := bytes.length + 8 * capacity
          tierCHeapCallSpec mpl h n 40 (decoderArgs bytes)
            (fun m => tierCBorrowDomain m.input bytes.length 1 ∧
              tierCBlockCount [8 * capacity] ≤ h.budget.liveCount ∧
              tierCBlockCost [8 * capacity] ≤ h.budget.liveCost)
            (fun m => inputBytes m.input bytes ∗
              pointsToBytes m.output ((appendRecord data.toNat capacity
                ⟨values, oldConsumed.toNat, oldError.toNat⟩).map UInt8.toBitVec) ∗
              tierCOwnedVec h data 8 8 values.length capacity (values.map wordLE).flatten)
            (fun m budget => ∃∗ newData : BitVec 64, ∃∗ newCapacity : Nat,
              inputBytes m.input bytes ∗
              pointsToBytes m.output ((appendRecord newData.toNat newCapacity r).map UInt8.toBitVec) ∗
              tierCOwnedVec h newData 8 8 r.values.length newCapacity (r.values.map wordLE).flatten ∗
              ⌜newCapacity = tierCVecCapacity 4 capacity r.values.length ∧
                capacity ≤ newCapacity ∧
                (capacity < r.values.length → capacity < newCapacity) ∧
                (r.values.length ≤ capacity → newData = data ∧ newCapacity = capacity) ∧
                TierCHeapBudgetPost h n [8 * capacity] [8 * newCapacity] budget⌝) r.error
            (fun h _ => TierCHeapResourcesFit h (tierCDecodeSize bytes + 8 * capacity))) := by
  intro hnew ctx hAlloc h bytes old data capacity oldConsumed oldError
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes old data capacity oldConsumed oldError
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCAppendSpec, tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr (Proofs.tierCU64DecodeFundingResourcesFit_of_heap h _ s
          hp.2.2.2.2.2)⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


/-- Shape-sensitive nested funding admits every previous caller and preserves
all output, ownership, return, ABI and historical budget guarantees. -/
theorem EncodeVecVecU8Correct_strengthens : EncodeVecVecU8Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface };
    ∀ (values : List (List UInt8)) (ptrs : List (BitVec 64)) (initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_vec_u8"
        (fun mpl =>
          let n := tierCNestedSize values
          let result := encodeVecVecU8Result values
          tierCHeapCallSpec mpl h n (if false then 0 else 40)
            (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)] ++
              if false then [] else [(.x2, m.output)])
            (fun m => tierCNestedDomain m.input values ptrs ∧ result.length < 2^63 ∧
              (false = false → initial.length = 40))
            (fun m => tierCNestedInput m.input values ptrs ∗
              if false then emp else pointsToBytes m.output (initial.map UInt8.toBitVec))
            (fun m budget => tierCNestedInput m.input values ptrs ∗
              if false then ⌜TierCHeapBudgetPost h n [] [] budget⌝
              else tierCFreshOutput h n 1 1 m.output result result.length budget)
            (if false then result.length else 0)) := by
  intro hnew ctx hAlloc h values ptrs initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc values ptrs initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCEncodeNestedSpec, tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCNestedEncodeFundingResourcesFit_of_heap h values s hp.2.2.2.2.2⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


/-- Shape-sensitive nested funding admits every previous caller and preserves
all output, ownership, return, ABI and historical budget guarantees. -/
theorem LengthVecVecU8Correct_strengthens : LengthVecVecU8Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface };
    ∀ (values : List (List UInt8)) (ptrs : List (BitVec 64)),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_vec_u8"
        (fun mpl =>
          let n := tierCNestedSize values
          let result := encodeVecVecU8Result values
          tierCHeapCallSpec mpl h n (if true then 0 else 40)
            (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)] ++
              if true then [] else [(.x2, m.output)])
            (fun m => tierCNestedDomain m.input values ptrs ∧ result.length < 2^63 ∧
              (true = false → ([] : List UInt8).length = 40))
            (fun m => tierCNestedInput m.input values ptrs ∗
              if true then emp else pointsToBytes m.output ([].map UInt8.toBitVec))
            (fun m budget => tierCNestedInput m.input values ptrs ∗
              if true then ⌜TierCHeapBudgetPost h n [] [] budget⌝
              else tierCFreshOutput h n 1 1 m.output result result.length budget)
            (if true then result.length else 0)) := by
  intro hnew ctx hAlloc h values ptrs
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc values ptrs
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCEncodeNestedSpec, tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Proofs.tierCNestedEncodeFundingResourcesFit_of_heap h values s hp.2.2.2.2.2⟩
      (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


/-- The resource direction is contravariant: every old caller remains
admitted by the count-refined nested decoder. -/
theorem TierCNestedDecodeResourcesFit_strengthens (h : HeapContext) (n : Nat) (s : State) :
    TierCHeapResourcesFit h n s → TierCNestedDecodeResourcesFit h n s :=
  Proofs.tierCNestedDecodeResourcesFit_of_heap h n s

/-- Count-refined nested decode strengthens the preceding consumed-item
contract, with identical return, ownership and budget postconditions. -/
theorem DecodeVecVecU8Correct_prefix_strengthens : DecodeVecVecU8Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCNestedOutput h bytes.length m.output (decodeVecVecU8Result bytes) budget)
          (decodeVecVecU8Result bytes).error
          (fun h _ => TierCHeapResourcesFit h (tierCDecodeSize bytes))) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr (Proofs.tierCNestedDecodeResourcesFit_of_heap h _ s hp.2.2.2.2.2)⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- Every preceding refined nested caller is still admitted. -/
theorem TierCNestedDecodeCallResourcesFit_strengthens (h : HeapContext) (bytes : List UInt8)
    (s : State) :
    TierCNestedDecodeResourcesFit h (tierCDecodeSize bytes) s →
      TierCNestedDecodeCallResourcesFit h bytes s := Or.inr

/-- Every preceding linear raw caller is still admitted. -/
theorem TierCRawCallResourcesFit_strengthens (h : HeapContext) (bytes : List UInt8) (s : State) :
    TierCRawResourcesFit h (decodeRawResult bytes).spans.length s →
      TierCRawCallResourcesFit h bytes s := Or.inr

/-- Resource-free header returns preserve every caller admitted by the preceding
count-refined contract, with all postconditions unchanged. -/
theorem DecodeVecVecU8Correct_refined_strengthens : DecodeVecVecU8Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCNestedOutput h bytes.length m.output (decodeVecVecU8Result bytes) budget)
          (decodeVecVecU8Result bytes).error
          (fun h _ => TierCNestedDecodeResourcesFit h (tierCDecodeSize bytes))) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr hp.2.2.2.2.2⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


/-- The first-child branch retains every preceding outer-header-only caller. -/
theorem TierCNestedDecodeCallResourcesFit_header_strengthens (h : HeapContext)
    (bytes : List UInt8) (s : State) :
    (TierCNestedDecodeHeaderOnly bytes ∨ TierCNestedDecodeResourcesFit h (tierCDecodeSize bytes) s) →
      TierCNestedDecodeCallResourcesFit h bytes s :=
  fun hp => hp.elim (fun hn => Or.inl (Or.inl hn)) Or.inr

/-- First-child header returns preserve the entire preceding public contract. -/
theorem DecodeVecVecU8Correct_header_strengthens : DecodeVecVecU8Correct →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCNestedOutput h bytes.length m.output (decodeVecVecU8Result bytes) budget)
          (decodeVecVecU8Result bytes).error
          (fun h _ s => TierCNestedDecodeHeaderOnly bytes ∨
            TierCNestedDecodeResourcesFit h (tierCDecodeSize bytes) s)) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        hp.2.2.2.2.2.elim (fun hn => Or.inl (Or.inl hn)) Or.inr⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _

/-- Resource-free empty-list returns preserve the preceding linear raw
contract and every normal and forbidden-outcome guarantee. -/
theorem HeaderDecodeRawCorrect_linear_strengthens : HeaderDecodeRawCorrect →
    ∀ (ctx : HeapContext)
      (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)),
    let h := { ctx with iface := mallocngIface }; ∀ (bytes initial : List UInt8),
      alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
        (fun mpl => tierCHeapCallSpec mpl h bytes.length 56 (decoderArgs bytes)
          (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
          (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
          (fun m budget => inputBytes m.input bytes ∗
            tierCRawOutput h bytes.length m.output (decodeRawResult bytes) budget)
          (decodeRawResult bytes).error
          (fun h _ => TierCRawResourcesFit h (decodeRawResult bytes).spans.length)) := by
  intro hnew ctx hAlloc h bytes initial
  obtain ⟨hex, i, off, hlook, hok⟩ := hnew ctx hAlloc bytes initial
  refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
  apply subroutine_ok_mono_entails (hok mpl hpl)
  · intro m s
    apply sepConj_mono_left
    simp only [tierCHeapCallSpec]
    apply Entails.pure_left
    intro hp
    exact Entails.pure_right
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        Or.inr hp.2.2.2.2.2⟩ (Entails.refl _)
  · intro m s sf
    exact Entails.refl _


end CaseStudies.AlloyRlp
