module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact order of child-copy allocations; zero-length children skip malloc. -/
def nestedInputBudget : List (List UInt8) → MallocngBudget → MallocngBudget
  | [], b => b
  | v :: vs, b => nestedInputBudget vs (nestedInputNextBudget v b)

@[simp] theorem tierCBlockCount_cons (n : Nat) (ns : List Nat) :
    tierCBlockCount (n :: ns) = (if n = 0 then 0 else 1) + tierCBlockCount ns := by
  by_cases hn : n = 0 <;> simp [tierCBlockCount, hn, Nat.add_comm]

@[simp] theorem tierCBlockCost_cons (n : Nat) (ns : List Nat) :
    tierCBlockCost (n :: ns) = (if n = 0 then 0 else max n VerifiedLibraries.Mallocng.MallocngMinBlockCost) + tierCBlockCost ns := by
  by_cases hn : n = 0 <;> simp [tierCBlockCost, hn]

/-- Exact live accounting and historical-peak bounds for any number of child
copies, including arbitrarily interspersed empty children. -/
theorem nestedInputBudget_fields (values : List (List UInt8)) (b : MallocngBudget) :
    let after := nestedInputBudget values b
    let requests := values.map List.length
    after.liveCount = b.liveCount + tierCBlockCount requests ∧
    after.liveCost = b.liveCost + tierCBlockCost requests ∧
    b.peakCount ≤ after.peakCount ∧
    after.peakCount ≤ max b.peakCount (b.liveCount + tierCBlockCount requests) ∧
    b.peakCost ≤ after.peakCost ∧
    after.peakCost ≤ max b.peakCost (b.liveCost + tierCBlockCost requests) := by
  induction values generalizing b with
  | nil => simp [nestedInputBudget, tierCBlockCount, tierCBlockCost, Nat.le_max_left]
  | cons v vs ih =>
    have ht := ih (nestedInputNextBudget v b)
    by_cases he : v = []
    · simpa [nestedInputBudget, nestedInputNextBudget, he] using ht
    · have hn : v.length ≠ 0 := Nat.ne_of_gt (List.length_pos_iff.mpr he)
      simp only [nestedInputBudget, List.map_cons, tierCBlockCount_cons, tierCBlockCost_cons,
        hn, ↓reduceIte]
      simp only [nestedInputNextBudget, he, ↓reduceIte, mallocngAllocBudget] at ht ⊢
      omega

/-- Reviewed resources imply the actual helper's outer and child request
bounds, including both signed-size guards; no extra input restriction. -/
theorem nestedInput_resources (h : HeapContext) (values : List (List UInt8)) (s : State)
    (hfit : TierCHeapResourcesFit h (tierCNestedSize values) s) :
    24 * values.length < 2^63 ∧ 24 * values.length ≤ MallocngMaxAllocSize ∧
      ∀ v ∈ values, v.length < 2^63 ∧ v.length ≤ MallocngMaxAllocSize := by
  have hm := hfit.1
  change 64 * (16 * values.length + (values.map List.length).sum) + 256 ≤
    0x7fffffffffffeffe at hm
  refine ⟨by omega, by change _ ≤ 0x7fffffffffffeffe; omega, ?_⟩
  intro v hv
  have hl := nested_input_child_length values v hv
  constructor
  · omega
  · change _ ≤ 0x7fffffffffffeffe
    omega

end CaseStudies.AlloyRlp.Proofs
