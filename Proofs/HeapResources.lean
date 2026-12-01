module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import ProofLib.MallocngBridge

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Bounds obtained from the reviewed arbitrary allocator interface, not from
the concrete mallocng representation. Ownership is retained. -/
theorem heapEnv_bounds (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (budget : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv h.iface h.γ A h.tp h.brkStart budget ivs s ⊢
      ⌜(budget.liveCost ≤ budget.peakCost ∧ budget.liveCount ≤ budget.peakCount) ∧
        ivs.length ≤ 48 + 2 * budget.peakCount ∧
        (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ∧
        (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48)⌝ ∗
      MallocngEnv h.iface h.γ A h.tp h.brkStart budget ivs s := by
  have hb : h.iface.MallocngHeap h.γ A h.tp h.brkStart s.brk budget ivs ⊢
      ⌜(budget.liveCost ≤ budget.peakCost ∧ budget.liveCount ≤ budget.peakCount) ∧
        ivs.length ≤ 48 + 2 * budget.peakCount ∧
        (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ∧
        (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48)⌝ ∗
      h.iface.MallocngHeap h.γ A h.tp h.brkStart s.brk budget ivs := by
    apply Entails.extract_heap_fact
    intro hh ht
    have hb := facts.heap_footprint_bound h.γ A h.tp h.brkStart s.brk budget ivs hh ht
    exact ⟨hb.1, hb.2.1⟩
  unfold MallocngEnv
  refine Entails.trans (sepConj_mono_right hb) ?_
  refine Entails.pure_left fun hstate => Entails.pure_left fun hbound => ?_
  exact Entails.pure_right hbound
    (Entails.pure_right hstate (Entails.refl _))

theorem heap_stepBound_le (h : HeapContext) (n request peak : Nat)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h) :
    MallocngStepBound request peak ≤ heapStepReserve h n := by
  have halign : pageAlignUp (request + 8192) ≤ pageAlignUp (heapMaxRequest n + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold MallocngStepBound heapStepReserve
  unfold MallocngStepBound
  omega

/-- No-orphan postconditions transport the existing cover through repeated
calls, including mappings that were already dynamic before this call. -/
theorem heap_mappedCover_post (static ivs ivsf : List (BitVec 64 × Nat))
    (s0 sf : State)
    (hc : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (static ++ ivs) a)
    (hn : MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem) :
    ∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (static ++ ivsf) a := by
  intro a ha
  cases hm : (s0.mem.perm a).mapped with
  | false =>
    obtain ⟨iv, hiv, hin⟩ := hn a ha (Or.inl hm)
    exact ⟨iv, List.mem_append_right _ hiv, hin⟩
  | true =>
    obtain ⟨iv, hiv, hin⟩ := hc a hm
    rcases List.mem_append.mp hiv with hs | hd
    · exact ⟨iv, List.mem_append_left _ hs, hin⟩
    · obtain ⟨ivf, hif, hnf⟩ := hn a ha (Or.inr ⟨iv, hd, hin⟩)
      exact ⟨ivf, List.mem_append_right _ hif, hnf⟩

/-- Repack the current no-orphan cover and all interface-supplied interval
bounds without opening the concrete heap or losing allocator ownership. -/
theorem heapPostEnv_resources (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (budget : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sf : State)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a) :
    MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget ivs s0 sf ⊢
      ∃∗ ivsf : List (BitVec 64 × Nat),
        ⌜(budget.liveCost ≤ budget.peakCost ∧ budget.liveCount ≤ budget.peakCount) ∧
          ivsf.length ≤ 48 + 2 * budget.peakCount ∧
          (ivsf.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ∧
          (∀ iv ∈ ivsf, iv.1.toNat + iv.2 ≤ 2^48) ∧
          (∀ a, (sf.mem.perm a).mapped = true →
            MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
          MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem⌝ ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart budget ivsf sf := by
  unfold MallocngPostEnv
  refine Entails.sepExists_mono fun ivsf => ?_
  refine Entails.pure_left fun hn => ?_
  refine Entails.trans (heapEnv_bounds h facts A budget ivsf sf) ?_
  refine Entails.pure_left fun hb => Entails.pure_right ?_ (Entails.refl _)
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
    heap_mappedCover_post h.staticIvs ivs ivsf s0 sf hc hn, hn⟩

/-- The unchanged reviewed VA inequality excludes virtual exhaustion for
every request within its step envelope. The current heap may follow any
number of calls: only its current interval bounds and historical peaks matter.
This does not assume successful allocation or exclude physical exhaustion. -/
theorem heap_resources_gap (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (request peak sz : Nat)
    (hf : HeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ heapPeakCost h n)
    (hpn : budget.peakCount ≤ heapPeakCount h)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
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
  have hstep := heap_stepBound_le h n request peak hr hp
  have hlen : total.length ≤ h.staticIvs.length + 80 + 2 * heapPeakCount h := by
    simp only [total, List.length_append]
    omega
  have hcost : MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ≤
      MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hpc) _
  have hsum : (total.map Prod.snd).sum ≤
      (h.staticIvs.map Prod.snd).sum + heapMappedReserve h n := by
    simp only [total, List.map_append, List.sum_append]
    unfold heapMappedReserve
    omega
  have hmul : total.length * (sz + PAGE_SIZE) ≤
      (h.staticIvs.length + 80 + 2 * heapPeakCount h) * (heapStepReserve h n + 4096) :=
    Nat.mul_le_mul hlen (by change sz + 4096 ≤ _; omega)
  have hfit : MMAP_MIN_ADDR + (total.map Prod.snd).sum +
      total.length * (sz + PAGE_SIZE) + sz ≤ 2^48 := by
    have hv := hf.2.2.2.2
    change 65536 + _ + _ + _ ≤ _
    omega
  exact hasGap_of_mappedIntervals hcov hs ha hfit

/-- At the first allocator call the interval hypotheses follow from the
original reviewed environment; no additional memory-layout premise is needed. -/
theorem heap_initial_gap (h : HeapContext) (facts : MallocngIfaceFacts h.iface)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (n : Nat)
    (s0 sf : State) (R : SepProp) (request peak sz : Nat)
    (hf : HeapResourcesFit h n s0)
    (henv : s0.mem ⊨ MallocngEnv h.iface h.γ A h.tp h.brkStart
      h.budget h.dynamicIvs s0 ∗ R)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem)
    (hs : PAGE_SIZE ≤ sz) (ha : sz % PAGE_SIZE = 0)
    (hb : sz ≤ MallocngStepBound request peak) :
    MallocngHasGap sf.mem sz := by
  have henv' := Satisfies.of_entails henv
    (sepConj_mono_left (heapEnv_bounds h facts A h.budget h.dynamicIvs s0))
  rw [sepConj_assoc, satisfies_pure_sepConj] at henv'
  exact heap_resources_gap h n s0 s0 sf h.budget h.dynamicIvs request peak sz hf
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) henv'.1.2.1 henv'.1.2.2.1
    hf.2.2.1 hr hp hd hs ha hb

/-- After virtual exhaustion has been ruled out, the stock OOM predicate can
only witness a shortage of physical memory. No stronger realloc bound is
silently substituted for the one in its public contract. -/
theorem heap_oom_phys (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hf : HeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ heapPeakCost h n)
    (hpn : budget.peakCount ≤ heapPeakCount h)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
    (hsan : MallocngSanitizedSvc svc)
    (ho : MallocngOomCond svc request peak s0 sf) :
    ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
      sz ≤ heapStepReserve h n ∧ sf.physMemAvail < sz := by
  obtain ⟨sz, hs, ha, hb, hor⟩ := ho.2.2.2.2 hsan
  have hgap := heap_resources_gap h n sInit s0 sf budget ivs request peak sz
    hf hpc hpn hil his hc hr hp ho.2.2.2.1 hs ha hb
  refine ⟨sz, hs, ha, Nat.le_trans hb (heap_stepBound_le h n request peak hr hp), ?_⟩
  exact hor.resolve_left (not_not_intro hgap)

/-- Complete OOM discharge once actual execution supplies conservation and a
bound on the increase in writable bytes since export entry. These are explicit
remaining machine-execution obligations, not extra export preconditions. In
particular, physical-memory sufficiency is not inferred from a VA cover alone. -/
theorem heap_oom_false_of_rw_bound (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hf : HeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ heapPeakCost h n)
    (hpn : budget.peakCount ≤ heapPeakCount h)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
    (hsan : MallocngSanitizedSvc svc)
    (hconserve : physPlusRw sf = physPlusRw sInit)
    (hrw : rwBytes sf.mem ≤ rwBytes sInit.mem + heapMappedReserve h n)
    (ho : MallocngOomCond svc request peak s0 sf) : False := by
  obtain ⟨sz, _, _, hb, hphys⟩ := heap_oom_phys h n sInit s0 sf budget ivs svc request peak
    hf hpc hpn hil his hc hr hp hsan ho
  have hreserve := hf.2.1
  unfold physPlusRw at hconserve
  omega

end CaseStudies.AlloyRlp.Proofs
