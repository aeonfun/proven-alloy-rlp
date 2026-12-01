module

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryLoading
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib VerifiedLibraries
open CaseStudies.AlloyRlp.Proofs

/-! The carried table and the retained stock support have exactly the same loaded
bytes. Empty placeholder blocks require only fallback-base alignment, which is
available from a valid extracted placement. These lemmas change loading, not
allocator specifications or abnormal outcomes. -/

theorem stockIndex_lt {i : Nat} (hi : i ∈ heapAllocatorStockIndices) : i < 24 := by
  have h : heapAllocatorStockIndices.all (fun i => decide (i < 24)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem stockLoaded_of_carriedLoaded {mpl : MultiPlacement} {m : Memory}
    (h : heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) m) :
    heapStockLoaded mpl heapAllocatorStockIndices m := by
  intro i hi
  exact Program.CodeLoaded.of_base_code (h i (by simpa using stockIndex_lt hi))
    (heapAllocatorCarried_base_eq mpl i).symm
    (heapAllocatorCarried_code_eq_of_mem (stockIndex_lt hi) hi).symm

theorem carriedLoaded_of_stockLoaded {mpl : MultiPlacement} {m : Memory}
    (hp : alloyRlpHeapMultiLib.Placeable mpl)
    (h : heapStockLoaded mpl heapAllocatorStockIndices m) :
    heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) m := by
  intro i hi
  have hi24 : i < 24 := by simpa using hi
  cases hidx : heapAllocatorIndex i with
  | none =>
    refine heapAllocator_codeLoaded_of_code_nil _ _
      (heapAllocatorCarried_base_blank hidx ▸ heapAllocator_base_zero_align hp) ?_
    exact heapAllocatorCarried_code_blank hi24 hidx
  | some k =>
    have hiS := heapAllocator_mem_stockIndices hi24 hidx
    exact Program.CodeLoaded.of_base_code (h i hiS)
      (heapAllocatorCarried_base_eq mpl i) (heapAllocatorCarried_code_eq_of_mem hi24 hiS)

/-- Restricted loading also suffices when validity is supplied directly for
 the carried table, as in the Tier C allocator adapter. -/
theorem carriedLoaded_of_stockLoaded_of_placeable {mpl : MultiPlacement} {m : Memory}
    (hp : heapAllocatorCarried.Placeable (heapAllocatorSparsePlacement mpl))
    (h : heapStockLoaded mpl heapAllocatorStockIndices m) :
    heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) m := by
  intro i hi
  have hi24 : i < 24 := by simpa using hi
  cases hidx : heapAllocatorIndex i with
  | none =>
    have hb := (heapAllocatorCarried.placeable_blockLib hi hp).text
    rw [heapAllocatorCarried_blockLib_blank hi24 hidx] at hb
    apply heapAllocator_codeLoaded_of_code_nil _ _
      (show ((heapAllocatorSparsePlacement mpl).base i).toNat % 4 = 0 from hb.base_aligned)
    exact heapAllocatorCarried_code_blank hi24 hidx
  | some k =>
    have hiS := heapAllocator_mem_stockIndices hi24 hidx
    exact Program.CodeLoaded.of_base_code (h i hiS)
      (heapAllocatorCarried_base_eq mpl i) (heapAllocatorCarried_code_eq_of_mem hi24 hiS)

/-- Transfer a carried entry contract to the exact stock program and restricted
loader used by `AllocatorContract`. The only extra input is valid extracted
placement geometry; no allocator behavior is assumed. -/
theorem stockEntry_of_carried {mpl : MultiPlacement} {i : Nat} {entry : BitVec 64}
    {α : Type} {spec : Spec α}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (hi : i ∈ heapAllocatorStockIndices)
    (h : subroutine_ok
      (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i) entry
      (heapCarriedWithCL (heapAllocatorSparsePlacement mpl) spec)) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) entry
      (withStockCL mpl heapAllocatorStockIndices spec) := by
  have h' := subroutine_ok_of_same_base_code (heapAllocatorCarried_base_eq mpl i)
    (heapAllocatorCarried_code_eq_of_mem (stockIndex_lt hi) hi)
    (fun pc => by simp only [MultiPlacedLib.externAt?_blockProgram_none]) rfl h
  refine subroutine_ok_mono h' ?_ ?_
  · intro x R s0 hs
    change s0.mem ⊨ (spec.pre x s0 ∗ ⌜heapStockLoaded mpl heapAllocatorStockIndices s0.mem⌝) ∗ R at hs
    change s0.mem ⊨ (spec.pre x s0 ∗
      ⌜heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) s0.mem⌝) ∗ R
    have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
    rw [rotate, satisfies_sepConj_pure] at hs ⊢
    exact ⟨hs.1, carriedLoaded_of_stockLoaded hp hs.2⟩
  · intro x R s0 sf hs
    change sf.mem ⊨ (spec.post x s0 sf ∗
      ⌜heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) sf.mem⌝) ∗ R at hs
    change sf.mem ⊨ (spec.post x s0 sf ∗ ⌜heapStockLoaded mpl heapAllocatorStockIndices sf.mem⌝) ∗ R
    have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
    rw [rotate, satisfies_sepConj_pure] at hs ⊢
    exact ⟨hs.1, stockLoaded_of_carriedLoaded hs.2⟩

/-- Entry transport using the carried table's own validity guard. -/
theorem stockEntry_of_carried_placeable {mpl : MultiPlacement} {i : Nat} {entry : BitVec 64}
    {α : Type} {spec : Spec α}
    (hp : heapAllocatorCarried.Placeable (heapAllocatorSparsePlacement mpl)) (hi : i ∈ heapAllocatorStockIndices)
    (h : subroutine_ok
      (heapAllocatorCarried.blockProgram (heapAllocatorSparsePlacement mpl) i) entry
      (heapCarriedWithCL (heapAllocatorSparsePlacement mpl) spec)) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) entry
      (withStockCL mpl heapAllocatorStockIndices spec) := by
  have h' := subroutine_ok_of_same_base_code (heapAllocatorCarried_base_eq mpl i)
    (heapAllocatorCarried_code_eq_of_mem (stockIndex_lt hi) hi)
    (fun pc => by simp only [MultiPlacedLib.externAt?_blockProgram_none]) rfl h
  refine subroutine_ok_mono h' ?_ ?_
  · intro x R s0 hs
    change s0.mem ⊨ (spec.pre x s0 ∗ ⌜heapStockLoaded mpl heapAllocatorStockIndices s0.mem⌝) ∗ R at hs
    change s0.mem ⊨ (spec.pre x s0 ∗
      ⌜heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) s0.mem⌝) ∗ R
    have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
    rw [rotate, satisfies_sepConj_pure] at hs ⊢
    exact ⟨hs.1, carriedLoaded_of_stockLoaded_of_placeable hp hs.2⟩
  · intro x R s0 sf hs
    change sf.mem ⊨ (spec.post x s0 sf ∗
      ⌜heapAllocatorCarried.CodeLoaded (heapAllocatorSparsePlacement mpl) sf.mem⌝) ∗ R at hs
    change sf.mem ⊨ (spec.post x s0 sf ∗ ⌜heapStockLoaded mpl heapAllocatorStockIndices sf.mem⌝) ∗ R
    have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
    rw [rotate, satisfies_sepConj_pure] at hs ⊢
    exact ⟨hs.1, stockLoaded_of_carriedLoaded hs.2⟩

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
