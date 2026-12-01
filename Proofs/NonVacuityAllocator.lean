module

public import CaseStudies.AlloyRlp.Theorems.AllocatorPremiseChecks
public import CaseStudies.AlloyRlp.Theorems.AllocatorContractProved
public import CaseStudies.AlloyRlp.Proofs.NonVacuityModel
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorPlacement

@[expose] public section
namespace CaseStudies.AlloyRlp.Witnesses
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open NonVacuity Proofs Proofs.PremiseChecks
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace NonVacuity

/-- Initialize directly at the sparse allocator's nominal base. The startup
predicate depends on the actual table/runtime addresses, never on that base. -/
private theorem allocator_model (lib : MultiPlacedLib) (mpl : MultiPlacement)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (pc : BitVec 64)
    (hl : ModelLayout lib mpl [] [])
    (hA : MallocngStartupResources A modelTp = MallocngStartupResources (heapMallocngAddrs mpl) modelTp) :
    ∃ (γ : GhostName) (m : Memory), lib.CodeLoaded mpl m ∧
      m ⊨ MallocngEnv CaseStudies.AlloyRlp.mallocngIface γ A modelTp modelBrk mallocngZeroBudget []
        (modelState m pc []) ∗ stackFrameAt modelSp 1024 := by
  obtain ⟨m, hcl, hm, _⟩ := model_memory lib mpl [] [] hl
  rw [callerData, inputBytes, List.map_nil, pointsToBytesRO_nil, pointsToBytes_nil,
    emp_sepConj, emp_sepConj] at hm
  rw [← sepConj_assoc] at hm
  have hs := Satisfies.of_sep_left hm
  rw [← hA] at hs
  have hi := VerifiedLibraries.Mallocng.Proofs.mallocngInitResources_ok A modelTp modelBrk
    (by decide) (by decide) (by unfold MallocngBrkStartWf; decide)
  have hh := Satisfies.of_bupd_frame_left hi hs
  rw [sepExists_sepConj_left, satisfies_sepExists] at hh
  obtain ⟨γ, hh⟩ := hh
  rw [← Proofs.allocatorInterface_upstream] at hh
  rw [memRegion_split_sub modelSp 8192 7168 1024, ← sepConj_assoc,
    sepConj_comm (mallocngIface.MallocngHeap γ A modelTp modelBrk modelBrk mallocngZeroBudget [])] at hh
  rw [sepConj_assoc] at hh
  have hh' := Satisfies.drop_left hh
  refine ⟨γ, m, hcl, ?_⟩
  rw [MallocngEnv, sepConj_assoc, satisfies_pure_sepConj]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rw [stackFrameAt_eq_memRegion modelSp 1024]
  simpa only [modelState] using hh'

abbrev freeArgs :=
  (0#64, modelSp, 0, modelTp, modelBrk, mallocngZeroBudget, ([] : List (BitVec 64 × Nat)))

abbrev freeView (mpl : MultiPlacement) := heapAllocatorSparsePlacement mpl
abbrev freeProgram (mpl : MultiPlacement) := mallocngLib.blockProgram (freeView mpl) 3
abbrev freeSpec (mpl : MultiPlacement) (γ : GhostName) :=
  withStockCL mpl heapAllocatorStockIndices
    (ToBaseSpec.toSpec (allocatorFreeSpec CaseStudies.AlloyRlp.mallocngIface γ
      (mallocngAddrsOfPlacement (freeView mpl))) ((freeView mpl).base 3))

private theorem freeWitness (mpl : MultiPlacement) (γ : GhostName) (m : Memory)
    (hc : Proofs.heapStockLoaded mpl heapAllocatorStockIndices m)
    (hm : m ⊨ MallocngEnv CaseStudies.AlloyRlp.mallocngIface γ
      (mallocngAddrsOfPlacement (freeView mpl)) modelTp modelBrk mallocngZeroBudget []
      (modelState m ((freeView mpl).base 3) []) ∗ stackFrameAt modelSp 1024) :
    ProgramWitness (freeProgram mpl) ((freeView mpl).base 3) (freeSpec mpl γ) freeArgs := by
  refine ⟨modelState m ((freeView mpl).base 3) [], ⟨rfl, rfl, ?_⟩, hc 3 (by decide +kernel), ?_⟩
  · change (modelState Memory.empty 0#64 []).spAligned = true
    decide +kernel
  · simp only [freeSpec, withStockCL, ToBaseSpec.toSpec, allocatorFreeSpec, freeArgs,
      ite_true, emp_sepConj]
    rw [sepConj_comm _ ⌜_⌝, satisfies_pure_sepConj]
    refine ⟨hc, ?_⟩
    rw [satisfies_pure_sepConj]
    refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
    · change (modelState Memory.empty 0#64 []).readReg64 .x0 = 0#64
      decide +kernel
    · trivial
    · exact hm

end NonVacuity

open CaseStudies.AlloyRlp.Witnesses.NonVacuity

theorem allocatorHeapGuard_free_ok_nonvacuous :
    alloyRlpHeapMultiLib.Placeable allocatorHeapValidPlacement ∧
    ∃ γ : GhostName, ProgramExercised (freeProgram allocatorHeapValidPlacement)
      ((freeView allocatorHeapValidPlacement).base 3) (freeSpec allocatorHeapValidPlacement γ) freeArgs := by
  obtain ⟨γ, m, hc, hm⟩ := allocator_model alloyRlpHeapMultiLib allocatorHeapValidPlacement
    (mallocngAddrsOfPlacement (freeView allocatorHeapValidPlacement))
    ((freeView allocatorHeapValidPlacement).base 3) (by decide +kernel) rfl
  exact ⟨allocatorHeapValidPlacement_placeable, γ,
    (freeWitness _ γ m (Proofs.heapStockLoaded_of_extracted hc) hm).exercise
      (allocatorHeapGuard_free_ok allocatorHeapValidPlacement_placeable γ)⟩

theorem allocatorTierCRawGuard_free_ok_nonvacuous :
    alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
    ∃ γ : GhostName, ProgramExercised (freeProgram (rawAllocatorHeapPlacement allocatorTierCValidPlacement))
      ((freeView (rawAllocatorHeapPlacement allocatorTierCValidPlacement)).base 3)
      (freeSpec (rawAllocatorHeapPlacement allocatorTierCValidPlacement) γ) freeArgs := by
  obtain ⟨γ, m, hc, hm⟩ := allocator_model alloyRlpTierCHeapMultiLib allocatorTierCValidPlacement
    (mallocngAddrsOfPlacement (freeView (rawAllocatorHeapPlacement allocatorTierCValidPlacement)))
    ((freeView (rawAllocatorHeapPlacement allocatorTierCValidPlacement)).base 3) (by decide +kernel) rfl
  exact ⟨allocatorTierCValidPlacement_placeable, γ,
    (freeWitness _ γ m (Proofs.Raw.raw_allocator_stock_loaded hc) hm).exercise
      (allocatorTierCRawGuard_free_ok allocatorTierCValidPlacement_placeable γ)⟩

theorem allocatorContract_of_placeable_nonvacuous :
    alloyRlpHeapMultiLib.Placeable allocatorHeapValidPlacement ∧
      AllocatorContract mallocngIface allocatorHeapValidPlacement :=
  ⟨allocatorHeapValidPlacement_placeable,
    allocatorContract_of_placeable _ allocatorHeapValidPlacement_placeable⟩

theorem allocatorContract_of_tierC_placeable_nonvacuous :
    alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement allocatorTierCValidPlacement) :=
  ⟨allocatorTierCValidPlacement_placeable,
    allocatorContract_of_tierC_placeable _ allocatorTierCValidPlacement_placeable⟩

theorem allocatorHeapGuard_nonempty_nonvacuous :
    ∃ mpl, alloyRlpHeapMultiLib.Placeable mpl := allocatorHeapGuard_nonempty

theorem allocatorTierCGuard_nonempty_nonvacuous :
    ∃ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl := allocatorTierCGuard_nonempty

theorem allocatorHeapGuard_excludes_countermodel_nonvacuous :
    (∃ mpl, alloyRlpHeapMultiLib.Placeable mpl) ∧
    ¬ alloyRlpHeapMultiLib.Placeable freeOutOfRangePlacement% :=
  ⟨allocatorHeapGuard_nonempty, allocatorHeapGuard_excludes_countermodel⟩

theorem allocatorTierCGuard_excludes_countermodel_nonvacuous :
    (∃ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl) ∧
    ¬ alloyRlpTierCHeapMultiLib.Placeable freeOutOfRangePlacement% :=
  ⟨allocatorTierCGuard_nonempty, allocatorTierCGuard_excludes_countermodel⟩

theorem allocatorTierCRawGuard_excludes_countermodel_image_nonvacuous :
    alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement ∧
    rawAllocatorHeapPlacement allocatorTierCValidPlacement ≠ freeOutOfRangePlacement% :=
  ⟨allocatorTierCValidPlacement_placeable,
    allocatorTierCRawGuard_excludes_countermodel_image allocatorTierCValidPlacement_placeable⟩

end CaseStudies.AlloyRlp.Witnesses
