module

public import CaseStudies.AlloyRlp.Proofs.HeapResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-! Whole-prefix accounting for the OOM strengthening. The bounds here are
obtained from the actual current allocator environment, not from a fresh
per-call mapping delta or an unrelated existential peak counter. -/

/-- No-orphan accounting and the current heap footprint bound every mapping
retained from all earlier allocations. The number of completed calls is
irrelevant; freed intervals need not accumulate in the witness. -/
theorem heap_prefix_mappedDelta (h : HeapContext) (n : Nat)
    (sInit sc : State) (budget : MallocngBudget)
    (ivsInit ivs : List (BitVec 64 × Nat))
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (hcount : budget.peakCount ≤ heapPeakCount h)
    (hlen : ivs.length ≤ 48 + 2 * budget.peakCount)
    (hbytes : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hno : MallocngNoOrphanMappings ivsInit ivs sInit.mem sc.mem) :
    MallocngMappedDelta (48 + 2 * heapPeakCount h)
      (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n)
      sInit.mem sc.mem := by
  refine ⟨ivs, by omega, ?_, ?_⟩
  · exact Nat.le_trans hbytes
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _)
  · intro a ha
    cases hi : (sInit.mem.perm a).mapped with
    | false => exact Or.inr (hno a ha (Or.inl hi))
    | true => exact Or.inl rfl

/-- Extract the prefix bound from ownership of the heap at the failing
allocator entry. The budget controlling the bound indexes that same heap. -/
theorem heap_prefix_mappedDelta_of_env (h : HeapContext)
    (facts : MallocngIfaceFacts h.iface) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (n : Nat)
    (sInit sc : State) (budget : MallocngBudget)
    (ivsInit ivs : List (BitVec 64 × Nat)) (R : SepProp)
    (henv : sc.mem ⊨ MallocngEnv h.iface h.γ A h.tp h.brkStart budget ivs sc ∗ R)
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (hcount : budget.peakCount ≤ heapPeakCount h)
    (hno : MallocngNoOrphanMappings ivsInit ivs sInit.mem sc.mem) :
    MallocngMappedDelta (48 + 2 * heapPeakCount h)
      (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n)
      sInit.mem sc.mem := by
  have hb := Satisfies.of_entails henv
    (sepConj_mono_left (heapEnv_bounds h facts A budget ivs sc))
  rw [sepConj_assoc, satisfies_pure_sepConj] at hb
  exact heap_prefix_mappedDelta h n sInit sc budget ivsInit ivs
    hcost hcount hb.1.2.1 hb.1.2.2.1 hno

/-- Combine all retained prefix mappings with the failing call's transient
mappings. This uses the actual allocator entry state as the shared endpoint. -/
theorem heap_mappedDelta_trans {sInit sc sf : State} {k₀ k₁ c₀ c₁ : Nat}
    (hp : MallocngMappedDelta k₀ c₀ sInit.mem sc.mem)
    (hf : MallocngMappedDelta k₁ c₁ sc.mem sf.mem) :
    MallocngMappedDelta (k₀ + k₁) (c₀ + c₁) sInit.mem sf.mem := by
  obtain ⟨ivs, hl, hb, hc⟩ := hp
  obtain ⟨delta, hdl, hdb, hdc⟩ := hf
  refine ⟨ivs ++ delta, ?_, ?_, ?_⟩
  · simpa only [List.length_append] using Nat.add_le_add hl hdl
  · simpa only [List.map_append, List.sum_append] using Nat.add_le_add hb hdb
  · intro a ha
    rcases hdc a ha with hold | hnew
    · rcases hc a hold with hi | ⟨iv, hiv, hin⟩
      · exact Or.inl hi
      · exact Or.inr ⟨iv, List.mem_append_left _ hiv, hin⟩
    · obtain ⟨iv, hiv, hin⟩ := hnew
      exact Or.inr ⟨iv, List.mem_append_right _ hiv, hin⟩

/-- Realloc's public effective-request allowance is retained explicitly.
This bound is intentionally separate from heapStepReserve: it does not
pretend the old physical-resource precondition excludes this OOM branch. -/
theorem heap_terminal_stepBound_le (h : HeapContext) (n request peak : Nat)
    (hr : request ≤ heapMaxRequest n + MaxAlignedAllocAlign)
    (hp : peak ≤ heapPeakCount h) :
    MallocngStepBound request peak ≤
      MallocngStepBound (heapMaxRequest n + MaxAlignedAllocAlign) (heapPeakCount h) := by
  have halign : pageAlignUp (request + 8192) ≤
      pageAlignUp (heapMaxRequest n + MaxAlignedAllocAlign + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold MallocngStepBound
  omega

/-- A full OOM footprint bound, including every completed allocation in the
prefix and the transient failing call, once the entry-state prefix invariant
has been supplied. No stronger resource precondition is introduced. -/
theorem heap_prefix_oom_mappedDelta (h : HeapContext) (n request peak : Nat)
    (sInit sc sf : State)
    (hpref : MallocngMappedDelta (48 + 2 * heapPeakCount h)
      (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n) sInit.mem sc.mem)
    (hr : request ≤ heapMaxRequest n + MaxAlignedAllocAlign)
    (hp : peak ≤ heapPeakCount h)
    (ho : MallocngOomCond Syscall.standard request peak sc sf) :
    MallocngMappedDelta (64 + 2 * heapPeakCount h)
      (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n +
        MallocngStepBound (heapMaxRequest n + MaxAlignedAllocAlign) (heapPeakCount h))
      sInit.mem sf.mem := by
  obtain ⟨ivs, hl, hb, hc⟩ := heap_mappedDelta_trans hpref ho.2.2.2.1
  refine ⟨ivs, by omega, ?_, hc⟩
  have hs := heap_terminal_stepBound_le h n request peak hr hp
  omega

/-- The strengthened OOM witness bounds current live cost and count at
the actual failing entry, not just the request of the last call. The same
heap also supplies interval bounds for every retained allocator mapping. -/
theorem heapAllocatorBudgetAtEntry_live_bounds (mpl : Arm64.Obj.MultiPlacement)
    (h : HeapContext) (facts : MallocngIfaceFacts h.iface) (n peak : Nat) (s0 sc : State)
    (hb : HeapAllocatorBudgetAtEntry mpl h n peak s0 sc) :
    ∃ (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)),
      sc.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs mpl)
        h.tp h.brkStart budget ivs sc ∧
      budget.peakCount = peak ∧ budget.liveCount ≤ peak ∧
      budget.liveCost ≤ heapPeakCost h n ∧ budget.peakCost ≤ heapPeakCost h n ∧
      ivs.length ≤ 48 + 2 * peak ∧
      (ivs.map Prod.snd).sum ≤
        MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n := by
  obtain ⟨budget, ivs, hpeak, hcost, henv, hno⟩ := hb
  have hf := Satisfies.of_entails henv
    (heapEnv_bounds h facts (heapEntryMallocngAddrs mpl) budget ivs sc)
  rw [satisfies_pure_sepConj] at hf
  refine ⟨budget, ivs, henv, hpeak, ?_, ?_, hcost, ?_, ?_⟩
  · exact hpeak ▸ hf.1.1.2
  · exact Nat.le_trans hf.1.1.1 hcost
  · simpa only [hpeak] using hf.1.2.1
  · exact Nat.le_trans hf.1.2.2.1
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _)

/-- The public OOM alternative bounds mappings from export entry through the
whole retained prefix and the failing call. Unlike a standalone ghost heap
snapshot, the no-orphan chain relates the bound to the actual two memories. -/
theorem heapAllocatorTerminalOom_mapped_prefix_bound (mpl : Arm64.Obj.MultiPlacement)
    (h : HeapContext) (facts : MallocngIfaceFacts h.iface) (n : Nat) (s0 sf : State)
    (ht : HeapAllocatorTerminalOom mpl h n s0 sf) :
    ∃ sc : State,
      Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
      MallocngMappedDelta (48 + 2 * heapPeakCount h)
        (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n)
        s0.mem sc.mem ∧
      MallocngMappedDelta (64 + 2 * heapPeakCount h)
        (MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n +
          MallocngStepBound (heapMaxRequest n + MaxAlignedAllocAlign) (heapPeakCount h))
        s0.mem sf.mem := by
  obtain ⟨sc, request, peak, hs, _, _, hreq, hpeak, ho,
    budget, ivs, hbudgetPeak, hcost, henv, hno⟩ := ht
  have hcount : budget.peakCount ≤ heapPeakCount h := by simpa only [hbudgetPeak] using hpeak
  have hpref := heap_prefix_mappedDelta_of_env h facts (heapEntryMallocngAddrs mpl) n
    s0 sc budget h.dynamicIvs ivs emp (by simpa only [sepConj_emp] using henv)
    hcost hcount hno
  exact ⟨sc, hs, hpref, heap_prefix_oom_mappedDelta h n request peak s0 sc sf hpref hreq hpeak ho⟩

end CaseStudies.AlloyRlp.Proofs
