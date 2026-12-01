module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedTagStores

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The actual nested request has a strictly smaller recursion depth and
fits the original recursive stack. All bounds follow from the actual count
branch; no recursive-call correctness premise is used for this arithmetic. -/
theorem raw_slot_nested_parent_bounds {sc cnt inflight : Nat} (hsc : sc < 48)
    (hv : ValidNestedCnt sc cnt) (hi : inflight + allocSlotDepthBound sc ≤ 6) :
    let parent := sizeToClassUnits (cnt * sizeClass sc)
    let needed := cnt * slotStride sc + 12
    sc ≤ 19 ∧ sc < parent ∧ parent ≤ 24 ∧ needed ≤ nominalSlotCap parent ∧
    allocSlotDepthBound parent < allocSlotDepthBound sc ∧
    (inflight + 1) + allocSlotDepthBound parent ≤ 6 ∧
    (allocSlotDepthBound parent + 1) * 96 + 224 ≤ allocSlotDepthBound sc * 96 + 224 := by
  intro parent needed
  obtain ⟨h19, _, hlt, h24, hfit, hdepth⟩ := nestedParentSc_spec hsc hv
  change allocSlotDepthBound parent < allocSlotDepthBound sc at hdepth
  exact ⟨h19, hlt, h24, hfit, hdepth, by omega, by omega⟩

end CaseStudies.AlloyRlp.Proofs.Raw
