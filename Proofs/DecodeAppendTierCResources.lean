module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.HeapResources
public import CaseStudies.AlloyRlp.Proofs.HeapPhysical
public import VerifiedLibraries.Mallocng.Proofs.InternalPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option maxHeartbeats 8000000

theorem append_tierC_stepBound_le (h : HeapContext) (n request peak : Nat)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n) :
    MallocngStepBound request peak ≤ tierCStepReserve h n := by
  have halign : pageAlignUp (request + 8192) ≤ pageAlignUp (tierCMaxRequest n + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold MallocngStepBound tierCStepReserve
  unfold MallocngStepBound
  omega

/-- The unchanged reviewed VA inequality excludes virtual exhaustion for
every request within its step envelope. The current heap may follow any
number of calls: only its current interval bounds and historical peaks matter.
This does not assume successful allocation or exclude physical exhaustion. -/
theorem append_tierC_resources_gap (h : HeapContext) (n : Nat) (sInit s0 sf : State)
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
  have hstep := append_tierC_stepBound_le h n request peak hr hp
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

/-- At the first allocator call the interval hypotheses follow from the
original reviewed environment; no additional memory-layout premise is needed. -/
theorem append_tierC_initial_gap (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (n : Nat)
    (s0 sf : State) (R : SepProp) (request peak sz : Nat)
    (hf : TierCHeapResourcesFit h n s0)
    (henv : s0.mem ⊨ MallocngEnv h.iface h.γ A h.tp h.brkStart
      h.budget h.dynamicIvs s0 ∗ R)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem)
    (hs : PAGE_SIZE ≤ sz) (ha : sz % PAGE_SIZE = 0)
    (hb : sz ≤ MallocngStepBound request peak) :
    MallocngHasGap sf.mem sz := by
  have henv' := Satisfies.of_entails henv
    (sepConj_mono_left (heapEnv_bounds h facts A h.budget h.dynamicIvs s0))
  rw [sepConj_assoc, satisfies_pure_sepConj] at henv'
  exact append_tierC_resources_gap h n s0 s0 sf h.budget h.dynamicIvs request peak sz hf
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) henv'.1.2.1 henv'.1.2.2.1
    hf.2.2.1 hr hp hd hs ha hb

/-- After virtual exhaustion has been ruled out, the stock OOM predicate can
only witness a shortage of physical memory. No stronger realloc bound is
silently substituted for the one in its public contract. -/
theorem append_tierC_oom_phys (h : HeapContext) (n : Nat) (sInit s0 sf : State)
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
  have hgap := append_tierC_resources_gap h n sInit s0 sf budget ivs request peak sz
    hf hpc hpn hil his hc hr hp ho.2.2.2.1 hs ha hb
  refine ⟨sz, hs, ha, Nat.le_trans hb (append_tierC_stepBound_le h n request peak hr hp), ?_⟩
  exact hor.resolve_left (not_not_intro hgap)

/-- Complete OOM discharge once actual execution supplies conservation and a
bound on the increase in writable bytes since export entry. These are explicit
remaining machine-execution obligations, not extra export preconditions. In
particular, physical-memory sufficiency is not inferred from a VA cover alone. -/
theorem append_tierC_oom_false_of_rw_bound (h : HeapContext) (n : Nat) (sInit s0 sf : State)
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
  obtain ⟨sz, _, _, hb, hphys⟩ := append_tierC_oom_phys h n sInit s0 sf budget ivs svc request peak
    hf hpc hpn hil his hc hr hp hsan ho
  have hreserve := hf.2.1
  unfold physPlusRw at hconserve
  omega

theorem append_tierC_rwBytes_reserve (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request peak : Nat)
    (hpc : budget.peakCost ≤ tierCPeakCost h n)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n)
    (hc : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem) :
    rwBytes sf.mem ≤ rwBytes sInit.mem + tierCMappedReserve h n := by
  have hb := heap_rwBytes_le_of_delta sInit.mem s0.mem sf.mem ivs
    16 (MallocngStepBound request peak) hc hu hd
  have hs := append_tierC_stepBound_le h n request peak hr hp
  have hcost := Nat.mul_le_mul_left MallocngLinearFactor hpc
  unfold tierCMappedReserve
  omega

/-- OOM discharge now requires pointwise ownership/permission and execution
conservation facts, rather than an assumed numeric physical bound. These
remain proof obligations for the actual allocator calls, not new public
export preconditions. -/
theorem append_tierC_oom_false_of_rwCover (h : HeapContext) (n : Nat) (sInit s0 sf : State)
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
    (hrw : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs)
    (ho : MallocngOomCond svc request peak s0 sf) : False :=
  append_tierC_oom_false_of_rw_bound h n sInit s0 sf budget ivs svc request peak hf
    hpc hpn hil his hc hr hp hsan hconserve
    (append_tierC_rwBytes_reserve h n sInit s0 sf budget ivs request peak hpc his hr hp
      hrw hu ho.2.2.2.1) ho

end CaseStudies.AlloyRlp.Proofs
