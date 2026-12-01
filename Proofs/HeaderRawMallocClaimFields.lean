module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocClaimCore
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2b

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Derive the slot-framing obligations for an actual availability claim
from the original owned core and allocator count invariant. -/
theorem raw_malloc_claim_fields [RlpRawPlaced]
    {brkStart brk : BitVec 64} {bud : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt} {g : GroupDesc} {req : Nat}
    (hwf : MallocngWF (rawAllocatorAddrs rawMpl).base brkStart brk bud.liveCost bud.peakCost st)
    (hcount : MallocngCountIvsWF bud ivs st)
    (hg : g ∈ st.groups) (hav : g.availMask ≠ 0#32)
    (hsc : g.sc < 48) (hfit : req ≤ nominalSlotCap g.sc) :
    let idx := ctz32DeBruijn g.availMask
    let g' := rawMallocClaimGroup g
    let st' := rawMallocClaimState st g
    st'.reservedMetas = [] ∧ totalLiveCount st' = totalLiveCount st ∧
    dynamicRootRegions st' = ivs ∧
    st'.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101 ∧
    Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st'.groups ∧
    g' ∈ st'.groups ∧ ∃ hIdx : idx < g'.slots.length,
    g'.slots[idx]'hIdx = .claimed ∧ req + 4 ≤ g'.stride ∧ g'.isMmapped = false := by
  intro idx g' st'
  obtain ⟨hidx, _, hmm, hmeta, hcnt, hdyn, _, hmem, _⟩ := claimFreeAvail_absorb hwf hg hav
  have hpeak : bud.peakCount ≤ (mallocngAllocBudget true req bud).peakCount := by
    dsimp [mallocngAllocBudget]; omega
  have hmeta0 := mallocngMetaCountInv_holds bud ivs st hcount
  have hdiv : (88 + 8 * bud.peakCount) / 101 ≤
      (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101 :=
    Nat.div_le_div_right (by omega)
  have hres : st.reservedMetas = [] := by
    have hi := hwf.inflight_wf
    have hl : st.reservedMetas.length = 0 := by omega
    simpa only [List.length_eq_zero_iff] using hl
  have hidx' : idx < g'.slots.length := by simpa [g', rawMallocClaimGroup, mkReplaceSlotGroup] using hidx
  refine ⟨hres, hcnt, hdyn.trans hcount.2.2.1.symm, ?_, ?_, hmem, hidx', ?_, ?_, hmm⟩
  · change (rawMallocClaimState st g).metaAreas.length ≤ _
    rw [hmeta]; omega
  · have hgrp := hcount.2.2.2.2.2.mono (V := (mallocngAllocBudget true req bud).peakCount + 6) (by omega)
    exact hgrp.map_ite g.metaPtr fun hm hs => hgrp g hg hm hs
  · simp [idx, g', mkReplaceSlotGroup]
  · have hstride := active_group_stride_ge hwf hg hsc hav
    have hsize := (sizeClass_bounds hsc).1
    change req + 4 ≤ g.stride
    dsimp [nominalSlotCap, slotStride] at hfit hstride
    omega

end CaseStudies.AlloyRlp.Proofs.Raw
