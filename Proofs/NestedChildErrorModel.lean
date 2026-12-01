module

public import CaseStudies.AlloyRlp.Proofs.NestedChildBudget
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8ErrorPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

/-- Exact history before and after a failed scalar: no allocation if it was
first, otherwise every accepted push followed by release of the final block. -/
def nestedChildErrorBudget (values : List UInt8) (b : MallocngBudget) : MallocngBudget :=
  if values = [] then b else mallocngFreeBudget false (tierCVecCapacity 8 0 values.length)
    (nestedChildRunBudget 0 [] values b)

/-- The accepted prefix in the reviewed error model is bounded by the actual
payload, so the machine continuation's count bound adds no input assumption. -/
theorem nestedChild_error_prefix (bytes : List UInt8) (e : DecodeError)
    (he : decodeUIntItems 1 bytes.length bytes = .error e) :
    ∃ values bad : List UInt8, bytes = heapU8WireList values ++ bad ∧
      bad ≠ [] ∧ decodeUInt 1 bad = .error e ∧ values.length ≤ bytes.length := by
  obtain ⟨values, bad, hbytes, hbad, herr⟩ := heap_u8_items_error_prefix bytes.length bytes e (by omega) he
  refine ⟨values, bad, hbytes, hbad, herr, ?_⟩
  have hl := (heapU8WireList_length values).1
  simp only [hbytes, List.length_append]
  omega

/-- Exact failed-child history obeys the existing reviewed budget envelope,
including historical peaks from arbitrarily many real reallocations. -/
theorem nestedChildErrorBudget_post (h : HeapContext) (n : Nat) (values : List UInt8)
    (hc : values.length ≤ n) : HeapBudgetPost h n 0 (nestedChildErrorBudget values h.budget) := by
  by_cases hz : values = []
  · simp only [nestedChildErrorBudget, hz, ↓reduceIte]
    exact (by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega)
  · have hr := nestedChildRunBudget_post h n 0 [] values h.budget (by simp) (by simp)
      (by simpa using hc) ((by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega)) (by simp)
    have hcap : nestedChildRunCapacity 0 0 values.length = tierCVecCapacity 8 0 values.length := by
      simpa only [tierCVecCapacity, Nat.zero_add] using nestedChildRunCapacity_reviewed 0 values.length
    have hbounds := nestedChildRunCapacity_bounds 0 0 values.length (by omega) (by omega)
    have hp := List.length_pos_iff.mpr hz
    simp only [List.length_nil, hcap] at hr
    rw [nestedChildErrorBudget, ite_eq_right hz]
    exact heapBudgetPost_free h n _ _ (by omega) hr

end CaseStudies.AlloyRlp.Proofs
