module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBounds
public import CaseStudies.AlloyRlp.Proofs.HeapResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Monotonicity of the unchanged reviewed Tier C step envelope. -/
theorem tierC_stepBound_le (h : HeapContext) (n request peak : Nat)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n) :
    MallocngStepBound request peak ≤ tierCStepReserve h n := by
  have halign : pageAlignUp (request + 8192) ≤ pageAlignUp (tierCMaxRequest n + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold MallocngStepBound tierCStepReserve
  unfold MallocngStepBound
  omega

/-- The reviewed Tier C VA reserve rules out a missing gap at either
actual exact descriptor allocation once the current allocator environment's
proved interval bounds and no-orphan cover have been supplied. -/
theorem tierC_resources_gap (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (request peak sz : Nat)
    (hf : TierCHeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCPeakCost h n)
    (hpn : budget.peakCount ≤ tierCPeakCount h n)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem)
    (hs : PAGE_SIZE ≤ sz) (ha : sz % PAGE_SIZE = 0)
    (hb : sz ≤ MallocngStepBound request peak) :
    MallocngHasGap sf.mem sz := by
  obtain ⟨delta, hdl, hds, hdc⟩ := hd
  let total := (h.staticIvs ++ ivs) ++ delta
  have hcov : ∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals total a := by
    intro a hm
    rcases hdc a hm with hold | ⟨iv, hiv, hin⟩
    · obtain ⟨iv, hiv, hin⟩ := hc a hold
      exact ⟨iv, List.mem_append_left _ hiv, hin⟩
    · exact ⟨iv, List.mem_append_right _ hiv, hin⟩
  have hstep := tierC_stepBound_le h n request peak hr hp
  have hlen : total.length ≤ h.staticIvs.length + 80 + 2 * tierCPeakCount h n := by
    simp only [total, List.length_append]
    omega
  have hcost : MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ≤
      MallocngBaseOverhead + MallocngLinearFactor * tierCPeakCost h n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hpc) _
  have hsum : (total.map Prod.snd).sum ≤
      (h.staticIvs.map Prod.snd).sum + tierCMappedReserve h n := by
    simp only [total, List.map_append, List.sum_append]
    unfold tierCMappedReserve
    omega
  have hmul : total.length * (sz + PAGE_SIZE) ≤
      (h.staticIvs.length + 80 + 2 * tierCPeakCount h n) * (tierCStepReserve h n + 4096) :=
    Nat.mul_le_mul hlen (by change sz + 4096 ≤ _; omega)
  have hfit : MMAP_MIN_ADDR + (total.map Prod.snd).sum +
      total.length * (sz + PAGE_SIZE) + sz ≤ 2^48 := by
    have hv := hf.2.2.2.2
    unfold tierCVirtualReserve at hv
    change 65536 + _ + _ + _ ≤ _
    omega
  exact hasGap_of_mappedIntervals hcov hs ha hfit

/-- Under the unchanged reviewed VA bound, an exact allocator OOM can only
witness physical shortage. This does not assert physical conservation. -/
theorem tierC_oom_phys (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hf : TierCHeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCPeakCost h n)
    (hpn : budget.peakCount ≤ tierCPeakCount h n)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n)
    (hsan : MallocngSanitizedSvc svc)
    (ho : MallocngOomCond svc request peak s0 sf) :
    ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
      sz ≤ tierCStepReserve h n ∧ sf.physMemAvail < sz := by
  obtain ⟨sz, hs, ha, hb, hor⟩ := ho.2.2.2.2 hsan
  have hgap := tierC_resources_gap h n sInit s0 sf budget ivs request peak sz
    hf hpc hpn hil his hc hr hp ho.2.2.2.1 hs ha hb
  refine ⟨sz, hs, ha, Nat.le_trans hb (tierC_stepBound_le h n request peak hr hp), ?_⟩
  exact hor.resolve_left (not_not_intro hgap)

/-- Remaining execution obligations for physical OOM exclusion. These are
internal premises to discharge over actual allocator traces, not added
assumptions or preconditions of the public decoder contract. -/
theorem tierC_oom_false_of_rw_bound (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hf : TierCHeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCPeakCost h n)
    (hpn : budget.peakCount ≤ tierCPeakCount h n)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n)
    (hsan : MallocngSanitizedSvc svc)
    (hconserve : physPlusRw sf = physPlusRw sInit)
    (hrw : rwBytes sf.mem ≤ rwBytes sInit.mem + tierCMappedReserve h n)
    (ho : MallocngOomCond svc request peak s0 sf) : False := by
  obtain ⟨sz, _, _, hb, hphys⟩ := tierC_oom_phys h n sInit s0 sf budget ivs svc request peak
    hf hpc hpn hil his hc hr hp hsan ho
  have hreserve := hf.2.1
  unfold physPlusRw at hconserve
  omega


/-- Nondecreasing physical-plus-RW potential suffices for the same exact
OOM contradiction. The actual mprotect proof already supplies this weaker
execution obligation; equality need not be established globally. These
remain internal obligations, not additional public decoder premises. -/
theorem tierC_oom_false_of_potential_bound (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hf : TierCHeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCPeakCost h n)
    (hpn : budget.peakCount ≤ tierCPeakCount h n)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n)
    (hsan : MallocngSanitizedSvc svc)
    (hconserve : physPlusRw sInit ≤ physPlusRw sf)
    (hrw : rwBytes sf.mem ≤ rwBytes sInit.mem + tierCMappedReserve h n)
    (ho : MallocngOomCond svc request peak s0 sf) : False := by
  obtain ⟨sz, _, _, hb, hphys⟩ := tierC_oom_phys h n sInit s0 sf budget ivs svc request peak
    hf hpc hpn hil his hc hr hp hsan ho
  have hreserve := hf.2.1
  unfold physPlusRw at hconserve
  omega

/-- Every failing raw allocation is at most its exact descriptor request;
the count does not grow with the input suffix or descriptor count. -/
theorem raw_stepBound_le (h : HeapContext) (n request peak : Nat)
    (hr : request ≤ 16 * n) (hp : peak ≤ tierCRawPeakCount h) :
    MallocngStepBound request peak ≤ tierCRawStepReserve h n := by
  have halign : pageAlignUp (request + 8192) ≤ pageAlignUp (16 * n + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold MallocngStepBound tierCRawStepReserve
  unfold MallocngStepBound
  omega

/-- Gap exclusion using the exact two-call profile. The coarse current heap
footprint is still used here, but its count is independent of output size. -/
theorem raw_resources_gap (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (request peak sz : Nat)
    (hf : TierCRawResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCRawPeakCost h n)
    (hpn : budget.peakCount ≤ tierCRawPeakCount h)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ 16 * n) (hp : peak ≤ tierCRawPeakCount h)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem)
    (hs : PAGE_SIZE ≤ sz) (ha : sz % PAGE_SIZE = 0)
    (hb : sz ≤ MallocngStepBound request peak) :
    MallocngHasGap sf.mem sz := by
  obtain ⟨delta, hdl, hds, hdc⟩ := hd
  let total := (h.staticIvs ++ ivs) ++ delta
  have hcov : ∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals total a := by
    intro a hm
    rcases hdc a hm with hold | ⟨iv, hiv, hin⟩
    · obtain ⟨iv, hiv, hin⟩ := hc a hold
      exact ⟨iv, List.mem_append_left _ hiv, hin⟩
    · exact ⟨iv, List.mem_append_right _ hiv, hin⟩
  have hstep := raw_stepBound_le h n request peak hr hp
  have hlen : total.length ≤ h.staticIvs.length + 80 + 2 * tierCRawPeakCount h := by
    simp only [total, List.length_append]
    omega
  have hcost : MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ≤
      MallocngBaseOverhead + MallocngLinearFactor * tierCRawPeakCost h n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hpc) _
  have hsum : (total.map Prod.snd).sum ≤
      (h.staticIvs.map Prod.snd).sum + tierCRawMappedReserve h n := by
    simp only [total, List.map_append, List.sum_append]
    unfold tierCRawMappedReserve
    omega
  have hmul : total.length * (sz + PAGE_SIZE) ≤
      (h.staticIvs.length + 80 + 2 * tierCRawPeakCount h) * (tierCRawStepReserve h n + 4096) :=
    Nat.mul_le_mul hlen (by change sz + 4096 ≤ _; omega)
  have hfit : MMAP_MIN_ADDR + (total.map Prod.snd).sum +
      total.length * (sz + PAGE_SIZE) + sz ≤ 2^48 := by
    have hv := hf.2.2.2.2
    unfold tierCRawVirtualReserve at hv
    change 65536 + _ + _ + _ ≤ _
    omega
  exact hasGap_of_mappedIntervals hcov hs ha hfit

end CaseStudies.AlloyRlp.Proofs.Raw
