module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Actual stored little-endian words equal the independently reviewed payload. -/
theorem tierCU64AppendValueBytes_payload (values : List Nat) :
    tierCU64AppendValueBytes values = ((values.map wordLE).flatten).map UInt8.toBitVec := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    simp only [tierCU64AppendValueBytes_cons, List.map_cons, List.flatten_cons,
      List.map_append, wordLE_bytes, ih]

/-- The exact allocation, initialized words, all spare bytes and block token
transfer to the unchanged reviewed fresh-vector output. -/
theorem tierCVecU64_decode_output (h : HeapContext) (n : Nat)
    (values : List Nat) (data out : BitVec 64) (capacity consumed : Nat) (b : MallocngBudget)
    (hne : values ≠ []) (hc : capacity = tierCVecCapacity 4 0 values.length)
    (hb : 8 * capacity < 2^63)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data
      (8 * capacity, tierCU64AppendValueBytes values))
    (hbudget : TierCHeapBudgetPost h n [] [8 * capacity] b) :
    pointsToBytes out ((heapRecord data.toNat capacity
      ⟨(values.map wordLE).flatten, values.length, consumed, 0⟩).map UInt8.toBitVec) ∗
      (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, tierCU64AppendValueBytes values) ⊢
      tierCFreshOutput h n 8 8 out
        ⟨(values.map wordLE).flatten, values.length, consumed, 0⟩
        (tierCVecCapacity 4 0 values.length) b := by
  have hbounds := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  have hpos := List.length_pos_iff.mpr hne
  have hcap : capacity ≠ 0 := by omega
  have hlen : (values.map wordLE).flatten.length = 8 * values.length := by
    have hh := tierCU64AppendValueBytes_length values
    simpa only [tierCU64AppendValueBytes_payload, List.length_map] using hh
  have hp : (values.map wordLE).flatten.length = 8 * values.length ∧
      values.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
      8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 :=
    ⟨hlen, by omega, hwf.1,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) hwf.2.1),
      hb, Nat.le_of_lt hwf.2.2.1⟩
  have hshape : TierCFreshVecShape data 8 values.length capacity := by
    constructor <;> intro hz <;> omega
  simp only [tierCFreshOutput, HeapResult.error, ne_eq, not_true_eq_false, ↓reduceIte]
  apply Entails.sepExists_right data
  apply Entails.sepExists_right capacity
  apply Entails.trans (Entails.pure_right hp (Entails.refl _))
  have hfull : TierCFreshVecShape data 8 values.length capacity ∧
      capacity = tierCVecCapacity 4 0 values.length ∧
      TierCHeapBudgetPost h n [] [8 * capacity] b := ⟨hshape, hc, hbudget⟩
  apply Entails.trans (Entails.pure_right hfull (Entails.refl _))
  simp only [tierCOwnedVec, tierCVecStorage, hcap, ↓reduceIte,
    MallocngInitBlock, tierCU64AppendValueBytes_payload, List.length_map, hlen]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
