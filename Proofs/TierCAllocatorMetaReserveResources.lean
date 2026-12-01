module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- At a current concrete boundary, the original reviewed virtual allowance
funds any page-aligned request within the step reserve. Only the actual current
interval cover is used; no historical allocation sequence is accumulated. -/
theorem tierCAllocator_current_gap (h : HeapContext) (n : TierCFundingProfile) (sInit current : State)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (sz : Nat)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hlen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hcover : ∀ a, (current.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hpos : 4096 ≤ sz) (hal : 4096 ∣ sz) (hsize : sz ≤ tierCFundingStepReserve h n) :
    MallocngHasGap current.mem sz := by
  exact tierCFunding_resources_gap h n sInit current current b ivs
    (tierCFundingMaxRequest n) (tierCFundingPeakCount h n) sz hf hcost hcount hlen hsum hcover
    (Nat.le_refl _) (Nat.le_refl _)
    (⟨[], by simp, by simp, fun a ha => Or.inl ha⟩)
    hpos (Nat.mod_eq_zero_of_dvd hal) hsize

/-- The genuine exhausted-state reserve length fits the unchanged step
envelope by the full concrete slot partition and historical user count. -/
theorem tierCAllocatorMetaReserve_step_bound {inflight : Nat}
    {base brkStart brk : BitVec 64} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64)
    (h : HeapContext) (n : TierCFundingProfile) (hpeak : b.peakCount ≤ tierCFundingPeakCount h n) :
    4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) + 4096 ≤ tierCFundingStepReserve h n := by
  have havail : st.availMetaPages = [] := by
    rw [hw.guard_avail_wf.2.2.1, hcount]; rfl
  have hb := (metaAreas_mmap_bytes_le_allocMetaPlacedByteBound hw hinflight hfree hbump havail
    (Nat.le_trans hi.2.1 hi.1)).2.2.2.2
  have hm := Nat.mul_le_mul_left 325 hpeak
  unfold allocMetaPlacedByteBound at hb
  unfold tierCFundingStepReserve MallocngStepBound MallocngBaseOverhead
  omega

/-- A genuinely fresh batch followed by promotion of its second page leaves
every previously mapped permission unchanged. The real sanitization guard,
retained from the actual mmap SVC, is the only freshness fact used. -/
theorem tierCAllocatorMetaReserve_old_permissions (before after : Memory)
    (mb : BitVec 64) (len : Nat) (hlen : 8192 ≤ len)
    (hcan : before.canMap mb len = true)
    (hp : after.perm = (((before.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm) :
    ∀ a, (before.perm a).mapped = true → after.perm a = before.perm a := by
  intro a hm
  have hnot : ¬ (a - mb).toNat < len := by
    intro hin
    rw [Memory.canMap, Memory.allPerm_iff] at hcan
    have hh := hcan (a - mb).toNat hin
    have ha : mb + BitVec.ofNat 64 (a - mb).toNat = a := by bv_arith
    rw [ha, hm] at hh
    contradiction
  have hnotPage : ¬ (a - (mb + 4096#64)).toNat < 4096 := by
    intro hin
    apply hnot
    have he : a - mb = (a - (mb + 4096#64)) + 4096#64 := by bv_arith
    rw [he, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hp]
  simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero,
    decide_eq_false hnot, decide_eq_false hnotPage, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The successful fresh reserve cannot promote unrelated already-mapped
bytes. This permits the original-entry RW cover to propagate to the exact
successor dynamic roots, including guard and protected remainder pages. -/
theorem tierCAllocatorMetaReserve_upgrade (before after : Memory)
    (mb : BitVec 64) (len : Nat) (ivs : List (BitVec 64 × Nat)) (hlen : 8192 ≤ len)
    (hcan : before.canMap mb len = true)
    (hp : after.perm = (((before.mapZero mb len).setPermNonFrozen mb len Perm.protNone).setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm) :
    HeapRwUpgrade before after ivs := by
  intro a hm hrw
  exact Or.inl ((tierCAllocatorMetaReserve_old_permissions before after mb len hlen hcan hp a hm).symm.trans hrw)

/-- Rejected first-brk fallback propagates actual physical conservation and
RW cover relative to the original reviewed entry, and consumes at most one
physical page. The remaining step reserve follows from the original allowance;
the entire protected batch is not charged as physical backing. -/
theorem tierCAllocatorMetaFallbackPost_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Q : SepProp)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpeak : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hp : tierCAllocatorMetaFallbackPost s0 inflight γ brkStart b st errno sf Q) :
    ∃ mb : BitVec 64,
      let ivsf := dynamicRootRegions
        (tierCAllocatorMetaAfterReserve (tierCAllocatorMetaAfterBrkReject st) mb)
      sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
      physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
      ivsf.length = ivs.length + 2 ^ (st.ctx.metaAllocShift.toNat + 1) ∧
      (ivsf.map Prod.snd).sum = (ivs.map Prod.snd).sum +
        4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ∧
      s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧
      tierCFundingStepReserve h n ≤ sf.physMemAvail := by
  obtain ⟨mb, hfit, h0, hsp, hcs, hproc, hbrk, hc, hperm, hcan, hphys, hno, he⟩ := hp
  have hlo := (tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount).2.2.1
  have hup := tierCAllocatorMetaReserve_upgrade s0.mem sf.mem mb _ ivs hlo hcan hperm
  have ⟨hcf, hcovf⟩ := heap_physical_post sInit s0 sf ivs
    (dynamicRootRegions (tierCAllocatorMetaAfterReserve (tierCAllocatorMetaAfterBrkReject st) mb))
    hconserve hcover hup (by simpa only [hi.2.2.1] using hno) hc
  have hfoot := tierCAllocatorMetaAfterReserve_footprint hw hcount mb
  have hroots : dynamicRootRegions (tierCAllocatorMetaAfterReserve (tierCAllocatorMetaAfterBrkReject st) mb) =
      dynamicRootRegions (tierCAllocatorMetaAfterReserve st mb) := rfl
  have hr := tierCAllocator_current_step_reserve h n sInit s0 b ivs
    hf hpeak hsum hconserve hcover
  have hpage := tierCAllocator_page_le_step_reserve h n
  refine ⟨mb, h0, hcf, hcovf, ?_, ?_, hphys, by omega⟩
  · simpa only [hroots, hi.2.2.1] using hfoot.1
  · simpa only [hroots, hi.2.2.1] using hfoot.2

end CaseStudies.AlloyRlp.Proofs
