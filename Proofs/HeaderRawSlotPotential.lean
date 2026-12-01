module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- A scalar physical charge bound for one actual malloc, independent of
unrelated original permission combinations. It is proof vocabulary only. -/
def rawMallocPhysicalBound (request peakCount : Nat) : Nat :=
  request + 2097152 + 2048 * peakCount

def rawDecoderPhysicalBound (request : Nat) (b : MallocngBudget) : Nat :=
  rawMallocPhysicalBound request b.peakCount +
    rawMallocPhysicalBound request (mallocngAllocBudget true request b).peakCount

theorem raw_slot_charge_le_malloc (sc request peakCount : Nat) :
    rawSlotPhysicalBound sc peakCount ≤ rawMallocPhysicalBound request peakCount := by
  have hd := allocSlotDepthBound_le_three sc
  have hg := Cost.mallocngRootGroupBoundAt_le peakCount
  have hm := Nat.mul_le_mul_right (allocMetaPlacedByteBound peakCount)
    (show allocSlotDepthBound sc + 1 ≤ 4 by omega)
  unfold rawSlotPhysicalBound allocSlotPlacedByteBound allocMetaPlacedByteBound rawMallocPhysicalBound at *
  omega

/-- Actual instruction prefixes preserve physical-plus-RW potential. -/
theorem raw_slot_pure_potential {s0 sf : State} (hp : RawSlotPureStatePres s0 sf) :
    physPlusRw sf = physPlusRw s0 := by
  simp only [physPlusRw, hp.2.1, rwBytes_congr (fun a => congrFun hp.2.2 a)]

/-- Every terminal branch of the complete actual recursive allocator has
nondecreasing physical-plus-RW potential, including failures after arbitrary
successful metadata and recursive allocations. No resource-fit or successful
allocation premise is needed. -/
theorem raw_slot_recursive_oom_potential [RlpRawPlaced]
    {st : MallocngSt} {entry sf : State} {sc peakCount : Nat}
    (ho : RawSlotRecursiveOom st entry sf sc peakCount) : physPlusRw entry ≤ physPlusRw sf := by
  induction ho with
  | root h =>
    rcases h with hm | hr
    · exact Nat.le_of_eq hm.1.symm
    · exact hr.1
  | before hs hp _ ih =>
    rw [← raw_slot_pure_potential hp]
    exact ih
  | nested hh hp hd _ ih =>
    obtain ⟨hu, cnt, hc⟩ := hh.count
    have hcp := hc.2.2.2.2.2.2.2.2.2.1
    have hpre := raw_slot_pure_potential hh.entryCall.2.1
    have hcount := raw_slot_pure_potential hcp
    have hcall := raw_slot_pure_potential hp
    have hmeta := hh.metadata.2.2.2.1
    omega

/-- Actual terminal recursive histories also bound physical consumption. -/
theorem raw_slot_recursive_oom_charge [RlpRawPlaced]
    {st : MallocngSt} {entry sf : State} {sc peakCount : Nat}
    (ho : RawSlotRecursiveOom st entry sf sc peakCount) :
    entry.physMemAvail ≤ sf.physMemAvail + rawSlotPhysicalBound sc peakCount := by
  induction ho with
  | @root st entry sf sc peakCount h =>
    have hb : 4096 + allocMetaPlacedByteBound peakCount ≤ rawSlotPhysicalBound sc peakCount := by
      have h := allocMetaPlacedByteBound_le_allocSlot sc peakCount
      unfold rawSlotPhysicalBound
      have hm := Nat.mul_le_mul_right 4096 (show 1 ≤ allocSlotDepthBound sc + 1 by omega)
      omega
    rcases h with hm | hr
    · have he := hm.2.2.2
      omega
    · have he := hr.2.2.2.1
      omega
  | before hs hp _ ih =>
    rw [hp.2.1] at ih
    exact ih
  | @nested st0 st1 entry sm sr count call sf m sc pSc peakCount hh hp hd _ ih =>
    obtain ⟨hu, cnt, hc⟩ := hh.count
    have hcp := hc.2.2.2.2.2.2.2.2.2.1
    have he := hh.entryCall.2.1.2.1
    have hm := hh.physicalCharge
    have hb := raw_slot_physical_bound_nested (peakCount := peakCount) hd
    rw [hp.2.1, hcp.2.1] at ih
    omega

end CaseStudies.AlloyRlp.Proofs.Raw
