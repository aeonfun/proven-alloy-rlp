module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaResult

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Carry pending mappings alongside the current allocator roots through a
real no-orphan transition. Pending user mappings are explicit current intervals,
not fabricated roots of the concrete metadata model. -/
theorem tierCAllocatorMeta_noOrphans_pending {before after : Memory}
    {ivs ivsf : List (BitVec 64 × Nat)}
    (hn : MallocngNoOrphanMappings ivs ivsf before after)
    (pending : List (BitVec 64 × Nat)) :
    MallocngNoOrphanMappings (ivs ++ pending) (ivsf ++ pending) before after := by
  intro a hm hsrc
  rcases hsrc with hnew | ⟨iv, hiv, hin⟩
  · obtain ⟨iv, hiv, hin⟩ := hn a hm (Or.inl hnew)
    exact ⟨iv, List.mem_append_left _ hiv, hin⟩
  · rcases List.mem_append.mp hiv with hi | hp
    · obtain ⟨iv', hiv', hin'⟩ := hn a hm (Or.inr ⟨iv, hi, hin⟩)
      exact ⟨iv', List.mem_append_left _ hiv', hin'⟩
    · exact ⟨iv, List.mem_append_right _ hp, hin⟩

/-- The metadata return propagates the export-entry RW cover even when an
enclosing large allocation has already mapped its pending user region. -/
theorem tierCAllocatorMetaInitializedPost_pending_cover [RlpTierCHeapPlaced]
    {sInit s0 sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf pending : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Q : SepProp}
    (hp : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q)
    (hc : HeapRwCover sInit.mem s0.mem (ivs ++ pending)) :
    HeapRwCover sInit.mem sf.mem (ivsf ++ pending) := by
  obtain ⟨after, _, hivsf, _, _, _, _, _, _, _, _, hup, hn, _⟩ := hp
  rw [hivsf]
  apply heapRwCover_post sInit.mem s0.mem sf.mem (ivs ++ pending) _ hc
  · intro a hm hrw
    rcases hup a hm hrw with hold | ⟨iv, hiv, hin⟩
    · exact Or.inl hold
    · exact Or.inr ⟨iv, List.mem_append_left _ hiv, hin⟩
  · exact tierCAllocatorMeta_noOrphans_pending hn pending

/-- Successor mapped coverage with pending user mappings kept separate from
the concrete metadata roots. Both old dynamic and genuinely new bytes are
covered by the proved no-orphan transition. -/
theorem tierCAllocatorMetaInitializedPost_pending_mapped [RlpTierCHeapPlaced]
    {h : HeapContext} {s0 sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf pending : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Q : SepProp}
    (hp : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ (ivs ++ pending)) a) :
    ∀ a, (sf.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ (ivsf ++ pending)) a := by
  obtain ⟨after, _, hivsf, _, _, _, _, _, _, _, _, _, hn, _⟩ := hp
  rw [hivsf]
  have hnp := tierCAllocatorMeta_noOrphans_pending hn pending
  intro a hm
  by_cases hold : (s0.mem.perm a).mapped = true
  · obtain ⟨iv, hiv, hin⟩ := hc a hold
    rcases List.mem_append.mp hiv with hs | hd
    · exact ⟨iv, List.mem_append_left _ hs, hin⟩
    · obtain ⟨iv', hiv', hin'⟩ := hnp a hm (Or.inr ⟨iv, hd, hin⟩)
      exact ⟨iv', List.mem_append_right _ hiv', hin'⟩
  · obtain ⟨iv, hiv, hin⟩ := hnp a hm (Or.inl (Bool.eq_false_iff.mpr hold))
    exact ⟨iv, List.mem_append_right _ hiv, hin⟩

/-- Real prefix conservation, permission upgrades and bounded newly mapped
bytes derive the physical room for a following metadata call. This handles
mmap-before-metadata in the large malloc path without pretending its pending
user mapping is already in the concrete allocator root list. -/
theorem tierCAllocatorMeta_pending_physical (h : HeapContext) (n : TierCFundingProfile)
    (sInit before current : State) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (k bound : Nat)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hcover : HeapRwCover sInit.mem before.mem ivs)
    (hupgrade : HeapRwUpgrade before.mem current.mem ivs)
    (hdelta : MallocngMappedDelta k bound before.mem current.mem)
    (hconserve : physPlusRw current = physPlusRw sInit)
    (hbound : bound + 8192 ≤ tierCFundingStepReserve h n) :
    8192 ≤ current.physMemAvail ∧
    tierCFundingStepReserve h n ≤ current.physMemAvail - 8192 ∧
    tierCFundingStepReserve h n ≤ current.physMemAvail - 4096 := by
  have hrw := heap_rwBytes_le_of_delta sInit.mem before.mem current.mem ivs k bound
    hcover hupgrade hdelta
  have hallow := hf.2.1
  have hcost' := Nat.mul_le_mul_left MallocngLinearFactor hcost
  unfold tierCFundingPhysicalReserve at hallow
  unfold physPlusRw at hconserve
  omega

/-- The same actual prefix's bounded mapping delta derives every local
metadata VA gap within the reviewed step envelope. This result neither assumes
allocation success nor infers physical sufficiency from virtual coverage. -/
theorem tierCAllocatorMeta_pending_gap (h : HeapContext) (n : TierCFundingProfile)
    (sInit before current : State) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (k bound sz : Nat)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hlen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hmapped : ∀ a, (before.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hdelta : MallocngMappedDelta k bound before.mem current.mem)
    (hk : k ≤ 16) (hbound : bound ≤ tierCFundingStepReserve h n)
    (hpos : 4096 ≤ sz) (hal : 4096 ∣ sz) (hsz : sz ≤ tierCFundingStepReserve h n) :
    MallocngHasGap current.mem sz := by
  have hd : MallocngMappedDelta 16 (tierCFundingStepReserve h n) before.mem current.mem := by
    obtain ⟨delta, hl, hs, hc⟩ := hdelta
    exact ⟨delta, Nat.le_trans hl hk, Nat.le_trans hs hbound, hc⟩
  exact tierCFunding_resources_gap h n sInit before current b ivs (tierCFundingMaxRequest n) (tierCFundingPeakCount h n) sz
    hf hcost hcount hlen hsum hmapped (Nat.le_refl _) (Nat.le_refl _) hd
    hpos (Nat.mod_eq_zero_of_dvd hal) hsz

end CaseStudies.AlloyRlp.Proofs
