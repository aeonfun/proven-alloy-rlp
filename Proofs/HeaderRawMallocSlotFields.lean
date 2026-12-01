module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSlotCall
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotPotential

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- All budget/group/mapping obligations of malloc's actual join follow
from the original count invariant and complete recursive return fields. -/
theorem raw_malloc_slot_join_fields [RlpRawPlaced]
    {entry call returned : State} {st st1 : MallocngSt} {bud : MallocngBudget} {req : BitVec 64}
    {sc idx : Nat} {ivs : List (BitVec 64 × Nat)}
    (hwf : MallocngWFInflight 0 (rawAllocatorAddrs rawMpl).base entry.brkStart entry.brk bud.liveCost bud.peakCost st)
    (hc : MallocngCountIvsWF bud ivs st) (hd : RawMallocSmallDispatch entry call req sc)
    (hf : RawSlotFullFields sc req.toNat bud.peakCount st st1 call returned idx) :
    st1.reservedMetas = [] ∧ totalLiveCount st1 = totalLiveCount st ∧
    st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req.toNat bud).peakCount) / 101 ∧
    Cost.GroupsGrpBound ((mallocngAllocBudget true req.toNat bud).peakCount + 6) st1.groups ∧
    MallocngNoOrphanMappings ivs (dynamicRootRegions st1) entry.mem returned.mem ∧
    MallocngMappedDelta 16 (MallocngTightStepBound req.toNat bud.peakCount) entry.mem returned.mem := by
  rcases hf with ⟨_, hRes, _, _, hCount, hMeta, _, _, _, _, hNo, hDelta, hGroups⟩
  have hi := hwf.inflight_wf
  have hRes0 : st.reservedMetas = [] := List.length_eq_zero_iff.mp (by omega)
  have hClaim : totalClaimedSlots st = 0 := by omega
  have hPeak : bud.peakCount ≤ (mallocngAllocBudget true req.toNat bud).peakCount := by
    dsimp [mallocngAllocBudget]; omega
  have hMeta0 := hc.2.2.2.2.1
  have hDiv := Nat.div_le_div_right (c := 101) (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hPeak) 88)
  have hDepth := allocSlotDepthBound_le_three sc
  have hBound : allocSlotPlacedByteBound sc bud.peakCount ≤ MallocngTightStepBound req.toNat bud.peakCount := by
    have hb := allocSlotPlacedByteBound_le_slotReserve sc bud.peakCount
    rw [MallocngTightStepBound_eq]
    exact Nat.le_trans hb (Nat.le_max_left _ _)
  refine ⟨hRes.trans hRes0, hCount, by omega,
    hGroups hClaim _ (by omega) (hc.2.2.2.2.2.mono (by omega)), ?_, ?_⟩
  · intro a hm hs
    exact hNo a hm (by simpa only [hc.2.2.1, hd.perm] using hs)
  · exact MallocngMappedDelta.mono (by omega) hBound (mappedDelta_perm_left hd.perm hDelta)

end CaseStudies.AlloyRlp.Proofs.Raw
