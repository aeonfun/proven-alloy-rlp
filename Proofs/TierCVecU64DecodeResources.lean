module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Internal reached-call outcome with current reviewed budget bounds.
The realloc alignment allowance is kept explicitly; it is not silently
replaced by the smaller actual payload bound. -/
def TierCU64BoundedAllocatorOom [RlpTierCHeapPlaced] (h : HeapContext) (n : Nat)
    (s0 sf : State) : Prop :=
  ∃ b : MallocngBudget, ∃ ivs : List (BitVec 64 × Nat),
    ∃ old : Option (BitVec 64 × Nat × List (BitVec 8)), ∃ request : Nat,
      b.peakCount ≤ tierCPeakCount h n ∧ b.peakCost ≤ tierCPeakCost h n ∧
      request ≤ tierCMaxRequest n + MaxAlignedAllocAlign ∧
      TierCAllocatorResourceOom mallocngIface h.γ h.tp h.brkStart b ivs old request s0 sf

/-- The exact prefix history supplies the failing call's historical peaks
and request bound from the original reviewed input size alone. -/
theorem tierCU64AppendResourceOom_bounded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (values : List Nat) (s0 sf : State)
    (hn : values.length ≤ n)
    (ho : TierCU64AppendResourceOom mallocngIface h.γ h.tp h.brkStart
      0 [] values h.budget s0 sf) : TierCU64BoundedAllocatorOom h n s0 sf := by
  have hi : TierCU64AppendBudgetState h n 0 h.budget := by
    simp only [TierCU64AppendBudgetState, ↓reduceIte, Nat.add_zero, Nat.le_refl, true_and]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  obtain ⟨accepted, remaining, hv, hr, hb, data, ivs, ho⟩ :=
    tierCU64AppendResourceOom_budget h n hi (by omega) ho
  have hlen := congrArg List.length hv
  simp only [List.length_append] at hlen
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) accepted.length
  simp only [TierCU64AppendBudgetState, Nat.zero_add] at hb
  simp only [Nat.zero_add] at ho
  refine ⟨_, ivs, _, _, hb.2.2.2.1, hb.2.2.2.2.2, ?_, ho⟩
  unfold tierCU64GrowRequest tierCMaxRequest
  split <;> omega

/-- All original u64 decoder inputs against the unchanged reviewed pre and
return post, with the current bounded allocator environment and actual terminal
suffix retained internally. Whole allocator accounting is still required to
exclude this alternative before a public total-return export. -/
theorem tierCVecU64_decode_all_reviewed_entry_resources [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜TierCU64BoundedAllocatorOom h bytes.length s0 sf⌝) := by
  refine SepWP.mono
    (tierCVecU64_decode_all_reviewed_resources hAlloc h bytes initial m s0 hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  obtain ⟨values, hn, ho⟩ := hm.1
  exact ⟨tierCU64AppendResourceOom_bounded h bytes.length values s0 sf hn ho, hm.2⟩

/-- Actual current concrete WF/core ownership and interval bounds are
available at the same reached stock entry, even after arbitrarily many prior
growth calls. No heap invariant at the terminal state is required. -/
theorem tierCU64BoundedAllocatorOom_entry_model [RlpTierCHeapPlaced]
    {h : HeapContext} {n : Nat} {s0 sf : State}
    (ho : TierCU64BoundedAllocatorOom h n s0 sf) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    ∃ b : MallocngBudget, ∃ ivs : List (BitVec 64 × Nat), ∃ request : Nat,
      ∃ sc : State, ∃ st : MallocngSt,
        b.peakCount ≤ tierCPeakCount h n ∧ b.peakCost ≤ tierCPeakCost h n ∧
        request ≤ tierCMaxRequest n + MaxAlignedAllocAlign ∧
        Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) s0 sc ∧
        sc.status = .Running ∧ sc.spAligned = true ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sc.mem ∧
        MallocngCountIvsWF b ivs st ∧
        MallocngWFInflight 0 A.base h.brkStart sc.brk b.liveCost b.peakCost st ∧
        ivs.length ≤ 48 + 2 * b.peakCount ∧
        (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
        (∃ R : SepProp, sc.mem ⊨ MallocngCoreStA h.γ A h.brkStart sc.brk b.liveCost b.peakCost st ∗ R) ∧
        Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) sc sf ∧
        sf.status = .OutOfMemory ∧ MallocngOomCond Syscall.standard request b.peakCount sc sf := by
  dsimp only
  obtain ⟨b, ivs, old, request, hpn, hpc, hreq, sc, hpref, hr, ha, hcl,
    _, hown, htail, hf, hoom⟩ := ho
  obtain ⟨st, hcount, hwf, hcore⟩ := tierCAllocatorEntryOwned_model hown
  have hb := tierCAllocatorEntryOwned_bounds hown
  exact ⟨b, ivs, request, sc, st, hpn, hpc, hreq, hpref, hr, ha, hcl,
    hcount, hwf, hb.2.1, hb.2.2.1, hcore, htail, hf, hoom⟩

end CaseStudies.AlloyRlp.Proofs
