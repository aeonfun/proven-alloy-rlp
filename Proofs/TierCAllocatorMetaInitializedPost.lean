module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowResources
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSourceResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Common original-entry result for every initialized metadata path. The
successor is the actual concrete state, with its carved slot, all unrelated
groups/live authority, complete caller scratch/errno and current mapping cover.
This is an internal machine-proof postcondition, not a reviewed Spec change. -/
def tierCAllocatorMetaInitializedPost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (ivsf : List (BitVec 64 × Nat)) (sf : State) (Q : SepProp) : Prop :=
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  ∃ after : MallocngSt, TierCAllocatorMetaCallerPreserved st after ∧ ivsf = dynamicRootRegions after ∧
    after.metaAreas.length ≤ 1 + (88 + 8 * b.peakCount) / 101 ∧
    after.groups = st.groups ∧ after.liveMap = st.liveMap ∧
    after.reservedMetas = sf.readReg64 .x0 :: st.reservedMetas ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
    MallocngNoOrphanMappings ivs (dynamicRootRegions after) s0.mem sf.mem ∧
    (Q ⊢ stackFrame s0 144 ∗ ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk b.liveCost b.peakCost after ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))

/-- The original slot partition bounds the metadata-page successor, without
assuming an interval bound on the transient successor. -/
theorem tierCAllocatorMetaAppend_count {inflight : Nat} {base brkStart brk : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = []) (ap : BitVec 64) :
    (appendMetaArea st.metaAreas ap).length ≤ 1 + (88 + 8 * b.peakCount) / 101 := by
  exact Nat.le_trans (AllocMetaFullH.appendMetaArea_len_le_max ap hw hinflight hfree hbump
    (Nat.le_trans hi.2.1 hi.1)) (Nat.max_le.mpr ⟨hi.2.2.2.2.1, Nat.le_refl _⟩)

/-- Reassemble the extra scratch/errno frame around an existing-source
return into the common full original-entry post. -/
theorem tierCAllocatorMetaSourcePost_initialized [RlpTierCHeapPlaced]
    (s0 sf : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Q : SepProp) (hi : MallocngCountIvsWF b ivs st)
    (hp : tierCAllocatorMetaSourcePost s0 inflight γ brkStart b ivs st sf Q) :
    ∃ ivsf, tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf
      (Q ∗ memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) := by
  obtain ⟨after, ivsf, hstable, hcount, hgroups, hlive, hreserved, _, _, hsp, hcs, hproc,
    hbrk, hc, _hdebit, hup, hno, he⟩ := hp
  refine ⟨ivsf, after, hstable, hcount.2.2.1, hcount.2.2.2.2.1, hgroups, hlive, hreserved, hsp, hcs, hproc, hc, hup, ?_, ?_⟩
  · simpa only [hcount.2.2.1] using hno
  · apply Entails.trans (sepConj_mono_left he)
    have hstack : stackFrame s0 144 = stackFrame s0 128 ∗ memRegion (s0.sp - 144#64) 16 := by
      simp only [stackFrame]
      rw [memRegion_split (s0.sp - 144#64) 16 128 (by decide)]
      rw [show s0.sp - 144#64 + 16#64 = s0.sp - 128#64 by bv_arith]
      exact sepConj_comm _ _
    rw [hstack, hbrk]
    sep_entail

/-- Successful first-brk growth has the same common full-frame result. -/
theorem tierCAllocatorMetaBrkReturnPost_initialized [RlpTierCHeapPlaced]
    (s0 sf : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Q : SepProp)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hp : tierCAllocatorMetaBrkReturnPost s0 inflight γ brkStart b ivs st sf Q) :
    ∃ ivsf, tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf
      (Q ∗ memRegion (s0.sp - 144#64) 16 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) := by
  rcases hp with ⟨h0, hsp, hcs, hproc, hbrk, hperm, hphys, hc, hup, hno, he⟩
  refine ⟨dynamicRootRegions (tierCAllocatorMetaAfterBrk st s0.brk),
    tierCAllocatorMetaAfterBrk st s0.brk, (by constructor <;> rfl), rfl,
    tierCAllocatorMetaAppend_count hw hi hinflight hfree hbump s0.brk,
    rfl, rfl, ?_, hsp, hcs, hproc, hc, hup, hno, ?_⟩
  · rw [h0]; rfl
  · apply Entails.trans (sepConj_mono_left he)
    have hstack : stackFrame s0 144 = stackFrame s0 128 ∗ memRegion (s0.sp - 144#64) 16 := by
      simp only [stackFrame]
      rw [memRegion_split (s0.sp - 144#64) 16 128 (by decide)]
      rw [show s0.sp - 144#64 + 16#64 = s0.sp - 128#64 by bv_arith]
      exact sepConj_comm _ _
    rw [hstack]
    sep_entail

/-- The complete rejected-growth fallback also yields the common original
entry result. Freshness comes from the actual reserve handler, never a new
caller disjointness or allocation-success premise. -/
theorem tierCAllocatorMetaFallbackPost_initialized [RlpTierCHeapPlaced]
    (s0 sf : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Q : SepProp)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64)
    (hp : tierCAllocatorMetaFallbackPost s0 inflight γ brkStart b st errno sf Q) :
    ∃ ivsf, tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q := by
  obtain ⟨mb, hfit, h0, hsp, hcs, hproc, hbrk, hc, hperm, hcan, hphys, hno, he⟩ := hp
  have hlo := (tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount).2.2.1
  refine ⟨dynamicRootRegions (tierCAllocatorMetaAfterReserve (tierCAllocatorMetaAfterBrkReject st) mb),
    tierCAllocatorMetaAfterReserve (tierCAllocatorMetaAfterBrkReject st) mb, (by constructor <;> rfl), rfl,
    tierCAllocatorMetaAppend_count hw hi hinflight hfree hbump (mb + 4096#64),
    rfl, rfl, ?_, hsp, hcs, hproc, hc,
    tierCAllocatorMetaReserve_upgrade s0.mem sf.mem mb _ ivs hlo hcan hperm, ?_, ?_⟩
  · rw [h0]; rfl
  · simpa only [hi.2.2.1] using hno
  · rw [hbrk, h0]
    exact he

/-- Spatial strengthening preserves the common concrete return. -/
theorem tierCAllocatorMetaInitializedPost_mono [RlpTierCHeapPlaced]
    {s0 sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Q Q' : SepProp}
    (hp : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q)
    (he : Q' ⊢ Q) :
    tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q' := by
  obtain ⟨after, hstable, hi, hm, hg, hl, hr, hs, hcs, hp, hc, hu, hn, hq⟩ := hp
  exact ⟨after, hstable, hi, hm, hg, hl, hr, hs, hcs, hp, hc, hu, hn, Entails.trans he hq⟩

/-- The common result propagates the original physical/RW invariant to the
same interval list that indexes the returned concrete core. -/
theorem tierCAllocatorMetaInitializedPost_cover [RlpTierCHeapPlaced]
    (sInit s0 sf : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (ivsf : List (BitVec 64 × Nat)) (Q : SepProp)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hp : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q) :
    physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf := by
  obtain ⟨after, _, hivsf, _, _, _, _, _, _, _, hc, hup, hno, _⟩ := hp
  rw [hivsf]
  exact heap_physical_post sInit s0 sf ivs (dynamicRootRegions after)
    hconserve hcover hup hno hc

end CaseStudies.AlloyRlp.Proofs
