module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAvailableComplete
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaFullStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Retiring one available page while activating one metadata page preserves
both exact interval count and exact summed footprint. No historical pages
are added to the current cover. -/
theorem tierCAllocatorMetaAfterReuse_footprint {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hn : st.ctx.availMetaAreaCount ≠ 0#64) :
    let after := tierCAllocatorMetaAfterReuse st brkStart brk
    (dynamicRootRegions after).length = (dynamicRootRegions st).length ∧
    ((dynamicRootRegions after).map Prod.snd).sum =
      ((dynamicRootRegions st).map Prod.snd).sum := by
  have hpos : 0 < st.ctx.availMetaAreaCount.toNat :=
    Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq h0)
  have hcount : st.ctx.availMetaAreaCount.toNat =
      (st.ctx.availMetaAreaCount - 1#64).toNat + 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; exact hpos),
      BitVec.toNat_ofNat]
    omega
  have hmeta : (appendMetaArea st.metaAreas st.ctx.availMetaAreas).length =
      st.metaAreas.length + 1 := (appendMetaArea_props _ _).2.1
  have havail : st.availMetaPages.length = st.ctx.availMetaAreaCount.toNat := by
    rw [hw.guard_avail_wf.2.2.1, List.length_map, List.length_range]
  have hsum : ∀ {α : Type} (xs : List α),
      (xs.map (fun _ => (4096 : Nat))).sum = 4096 * xs.length := by
    intro α xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  dsimp only
  constructor
  · simp only [dynamicRootRegions, tierCAllocatorMetaAfterReuse, List.length_append,
      List.length_map, List.length_range, hmeta, havail]
    omega
  · simp only [dynamicRootRegions, tierCAllocatorMetaAfterReuse, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, hsum, List.length_range,
      hmeta, havail]
    omega

/-- The exact reused-page successor also satisfies the current count/interval
invariant. The new metadata-page bound follows from the old full slot
partition and actual inflight bound, not a new caller footprint assumption. -/
theorem tierCAllocatorMetaAfterReuse_counts {inflight : Nat}
    {base brkStart brk : BitVec 64} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hn : st.ctx.availMetaAreaCount ≠ 0#64) :
    let after := tierCAllocatorMetaAfterReuse st brkStart brk
    MallocngCountIvsWF b (dynamicRootRegions after) after := by
  dsimp only
  have hfoot := tierCAllocatorMetaAfterReuse_footprint hw hn
  have hbound := AllocMetaFullH.appendMetaArea_len_le_max st.ctx.availMetaAreas
    hw hinflight hfree hbump (Nat.le_trans hi.2.1 hi.1)
  refine ⟨hi.1, hi.2.1, rfl, ?_, ?_, hi.2.2.2.2.2⟩
  · rw [hfoot.1, ← hi.2.2.1]
    exact hi.2.2.2.1
  · exact Nat.le_trans hbound (Nat.max_le.mpr ⟨hi.2.2.2.2.1, Nat.le_refl _⟩)

/-- The actual zero-mapping-delta promotion and exact successor interval
cover leave no orphan mappings. Permission changes are not confused with
new mappings. -/
theorem tierCAllocatorMetaAfterReuse_no_orphans {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {m0 mf : Memory}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hn : st.ctx.availMetaAreaCount ≠ 0#64)
    (hd : MallocngMappedDelta 0 0 m0 mf) :
    MallocngNoOrphanMappings ivs
      (dynamicRootRegions (tierCAllocatorMetaAfterReuse st brkStart brk)) m0 mf := by
  intro a hm hsrc
  rcases hsrc with hnew | hin
  · have hold := AllocMetaFullH.mapped_mono_of_mappedDelta_zero hd a hm
    rw [hold] at hnew
    contradiction
  · rw [hi.2.2.1] at hin
    exact (tierCAllocatorMetaAfterReuse_intervals hw hn a).mpr hin

end CaseStudies.AlloyRlp.Proofs
