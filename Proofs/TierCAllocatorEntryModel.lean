module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorEntryTrace
public import CaseStudies.AlloyRlp.Proofs.TierCHeapResources
public import VerifiedLibraries.Mallocng.Proofs.Accounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Recover the current environment at the stock entry, with its original
budget and dynamic intervals. Realloc ownership remains in the frame. -/
theorem tierCAllocatorEntryOwned_environment [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {old : Option (BitVec 64 × Nat × List (BitVec 8))} {sc : State}
    (ho : TierCAllocatorEntryOwned J γ tp brkStart b ivs old sc) :
    ∃ R : SepProp, sc.mem ⊨ MallocngEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart b ivs sc ∗ R := by
  obtain ⟨R, hm⟩ := ho
  refine ⟨(match old with
    | none => emp
    | some (data, capacity, bytes) =>
      ⌜(MallocngInitBlock J γ).pureWf data (capacity, bytes)⌝ ∗
        (MallocngInitBlock J γ).interp data (capacity, bytes)) ∗
      stackFrameAt sc.sp mallocngStackBytes ∗ R, ?_⟩
  rcases old with _ | ⟨data, capacity, bytes⟩
  all_goals exact Satisfies.of_entails hm (by dsimp only at *; sep_entail)

/-- Opening the real interface supplies the actual allocator model and its
full WF invariant at the reached entry. No model at the terminal OOM state
is assumed; all original heap ownership is still witnessed at entry. -/
theorem tierCAllocatorEntryOwned_model [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {old : Option (BitVec 64 × Nat × List (BitVec 8))} {sc : State}
    (ho : TierCAllocatorEntryOwned mallocngIface γ tp brkStart b ivs old sc) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    ∃ st : MallocngSt,
      MallocngCountIvsWF b ivs st ∧
      MallocngWFInflight 0 A.base brkStart sc.brk b.liveCost b.peakCost st ∧
      ∃ R : SepProp, sc.mem ⊨ MallocngCoreStA γ A brkStart sc.brk b.liveCost b.peakCost st ∗ R := by
  dsimp only
  obtain ⟨R, hm⟩ := tierCAllocatorEntryOwned_environment ho
  have he := Satisfies.of_sep_left hm
  simp only [MallocngEnv, satisfies_pure_sepConj] at he
  have hh := he.2
  change sc.mem ⊨ MallocngHeapImpl γ _ tp brkStart sc.brk b ivs at hh
  rw [MallocngHeapImpl_eq] at hh
  have hc := Satisfies.of_sep_left hh
  rw [MallocngCoreImpl_eq] at hc
  have hs := Satisfies.of_sep_right hc
  simp only [satisfies_sepExists] at hs
  obtain ⟨st, hs⟩ := hs
  simp only [satisfies_pure_sepConj] at hs
  have hw := hs.2
  simp only [MallocngCoreStA, MallocngCoreStInflightA, satisfies_pure_sepConj] at hw
  exact ⟨st, hs.1, hw.1, emp, by simpa only [sepConj_emp] using hs.2⟩

/-- The entry resource witness supplies the real current interval/count/cost
bounds needed by the reviewed resource inequalities. -/
theorem tierCAllocatorEntryOwned_bounds [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {old : Option (BitVec 64 × Nat × List (BitVec 8))} {sc : State}
    (ho : TierCAllocatorEntryOwned mallocngIface γ tp brkStart b ivs old sc) :
    (b.liveCost ≤ b.peakCost ∧ b.liveCount ≤ b.peakCount) ∧
    ivs.length ≤ 48 + 2 * b.peakCount ∧
    (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
    (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48) := by
  obtain ⟨R, hm⟩ := tierCAllocatorEntryOwned_environment ho
  have he := Satisfies.of_sep_left hm
  simp only [MallocngEnv, satisfies_pure_sepConj] at he
  obtain ⟨hp, hh, _⟩ := Satisfies.elim he.2
  have hb := mallocngHeap_footprint_bound γ _ tp brkStart sc.brk b ivs hp hh
  exact ⟨hb.1, hb.2.1⟩

end CaseStudies.AlloyRlp.Proofs
