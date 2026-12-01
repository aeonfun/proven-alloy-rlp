module

public import CaseStudies.AlloyRlp.Proofs.NestedChildLoopModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
public import CaseStudies.AlloyRlp.Proofs.VecHeapCapacity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 VerifiedLibraries.Mallocng

/-- Both numeric guards used by the internal child loop follow from the
original reviewed Tier C resource condition, including for later children. -/
theorem nestedChild_tierC_numeric (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCHeapResourcesFit h n s) :
    n < 2^59 ∧ heapMaxRequest n ≤ MallocngMaxAllocSize := by
  have hn := tierC_resources_input_bound h n s hf
  have hm := hf.1
  unfold heapMaxRequest tierCMaxRequest at *
  constructor <;> omega

/-- The refined resource predicate preserves the numeric guards. -/
theorem nestedChild_tierC_numeric_refined (h : HeapContext) (n : Nat) (s : State)
    (hf : TierCNestedDecodeResourcesFit h n s) :
    n < 2^59 ∧ heapMaxRequest n ≤ MallocngMaxAllocSize := by
  have hm := hf.1
  change 64 * n + 256 ≤ 0x7fffffffffffeffe at hm
  unfold heapMaxRequest MallocngMaxAllocSize
  constructor <;> omega

/-- Capacity bound after every actual child push, including its initial
allocation and arbitrarily many doublings. -/
theorem nestedChildNextCapacity_bounds (capacity used : Nat)
    (hr : used ≤ capacity) (hs : capacity ≤ 2 * used + 8) :
    used + 1 ≤ nestedChildNextCapacity capacity used ∧
      nestedChildNextCapacity capacity used ≤ 2 * (used + 1) + 8 := by
  unfold nestedChildNextCapacity
  split <;> constructor <;> omega

theorem nestedChildRunCapacity_bounds (capacity used count : Nat)
    (hr : used ≤ capacity) (hs : capacity ≤ 2 * used + 8) :
    used + count ≤ nestedChildRunCapacity capacity used count ∧
      nestedChildRunCapacity capacity used count ≤ 2 * (used + count) + 8 := by
  induction count generalizing capacity used with
  | zero => simpa only [nestedChildRunCapacity, Nat.add_zero] using And.intro hr hs
  | succ count ih =>
    have hb := nestedChildNextCapacity_bounds capacity used hr hs
    simpa only [nestedChildRunCapacity, Nat.add_assoc, Nat.add_comm 1] using
      ih (nestedChildNextCapacity capacity used) (used + 1) hb.1 hb.2

/-- The exact recursively composed malloc/realloc history satisfies the
existing one-vector budget envelope. No successful allocator outcome is
postulated: this pure fact applies to the machine loop's successful branch. -/
theorem nestedChildRunBudget_post (h : HeapContext) (n capacity : Nat)
    (bs : List (BitVec 8)) (values : List UInt8) (b : MallocngBudget)
    (hr : bs.length ≤ capacity) (hs : capacity ≤ 2 * bs.length + 8)
    (ht : bs.length + values.length ≤ n)
    (hb : HeapBudgetPost h n capacity b) (hz : capacity = 0 → b = h.budget) :
    HeapBudgetPost h n (nestedChildRunCapacity capacity bs.length values.length)
      (nestedChildRunBudget capacity bs values b) := by
  induction values generalizing capacity bs b with
  | nil => simpa only [List.length_nil, nestedChildRunCapacity, nestedChildRunBudget] using hb
  | cons value values ih =>
    have hused : bs.length < n := by simp only [List.length_cons] at ht; omega
    have hrequest : max (2 * capacity) 8 ≤ heapMaxRequest n := by unfold heapMaxRequest; omega
    have hnext := nestedChildNextCapacity_bounds capacity bs.length hr hs
    have hnb : HeapBudgetPost h n (nestedChildNextCapacity capacity bs.length)
        (nestedChildNextBudget capacity bs b) := by
      by_cases hroom : bs.length < capacity
      · simpa only [nestedChildNextCapacity, nestedChildNextBudget, hroom, ↓reduceIte] using hb
      · have he : bs.length = capacity := by omega
        simp only [nestedChildNextCapacity, nestedChildNextBudget, hroom, ↓reduceIte]
        unfold nestedChildGrowBudget
        by_cases he0 : capacity = 0
        · simp only [he0, ↓reduceIte, Nat.mul_zero, Nat.zero_max, hz he0]
          exact heapBudgetPost_alloc h n 8 (by decide) (by unfold heapMaxRequest; omega)
        · simp only [he0, ↓reduceIte]
          exact heapBudgetPost_realloc h n capacity (max (2 * capacity) 8) bs b
            (by omega) (by omega) (by unfold heapMaxRequest; omega) hrequest hb
    have hnz : nestedChildNextCapacity capacity bs.length ≠ 0 := by omega
    have hind := ih (nestedChildNextCapacity capacity bs.length) (bs ++ [value.toBitVec])
      (nestedChildNextBudget capacity bs b)
      (by simpa only [List.length_append, List.length_singleton] using hnext.1)
      (by simpa only [List.length_append, List.length_singleton] using hnext.2)
      (by simp only [List.length_append, List.length_singleton]
          simp only [List.length_cons] at ht
          omega) hnb (by simp only [hnz, false_implies])
    simpa only [List.length_cons, nestedChildRunCapacity, nestedChildRunBudget,
      List.length_append, List.length_singleton, List.length_nil] using hind

end CaseStudies.AlloyRlp.Proofs
