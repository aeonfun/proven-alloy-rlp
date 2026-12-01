module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorOom
public import ProofLib.Hoare.Safety

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Resources at the reached stock entry, rather than at the terminal state.
The arbitrary separating frame is retained in the witness. Realloc additionally
remembers the original token, initialized prefix and spare capacity. -/
def TierCAllocatorEntryOwned [RlpTierCHeapPlaced] (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (old : Option (BitVec 64 × Nat × List (BitVec 8)))
    (sc : State) : Prop :=
  ∃ R : SepProp, sc.mem ⊨
    ((match old with
      | none => emp
      | some (data, capacity, bytes) =>
        ⌜(MallocngInitBlock J γ).pureWf data (capacity, bytes)⌝ ∗
          (MallocngInitBlock J γ).interp data (capacity, bytes)) ∗
      MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs sc ∗ stackFrameAt sc.sp mallocngStackBytes) ∗ R

/-- Actual failing stock call with its exact entry resources and both execution
segments. No ownership of the terminal allocator state is asserted. -/
def TierCAllocatorResourceOom [RlpTierCHeapPlaced] (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (old : Option (BitVec 64 × Nat × List (BitVec 8)))
    (request : Nat) (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) s0 sc ∧
    sc.status = .Running ∧ sc.spAligned = true ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sc.mem ∧
    (match old with
      | none => sc.pc = nestedMpl.base 22 ∧ request = (sc.readReg64 .x0).toNat
      | some (data, _, _) => sc.pc = nestedMpl.base 30 ∧ sc.readReg64 .x0 = data ∧
          request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign) ∧
    TierCAllocatorEntryOwned J γ tp brkStart b ivs old sc ∧
    Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) sc sf ∧
    sf.status = .OutOfMemory ∧
    MallocngOomCond Syscall.standard request b.peakCount sc sf

/-- Prefixing an actual caller execution changes neither the current budget
nor the failing call's resource witness and allocation ownership. -/
theorem tierCAllocatorResourceOom_prefix [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {old : Option (BitVec 64 × Nat × List (BitVec 8))} {request : Nat}
    {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps P s0 sm)
    (ho : TierCAllocatorResourceOom J γ tp brkStart b ivs old request sm sf) :
    TierCAllocatorResourceOom J γ tp brkStart b ivs old request s0 sf := by
  obtain ⟨sc, hc, hr, ha, hcl, he, hown, ht, hf, ho⟩ := ho
  exact ⟨sc, (nestedAllocator_prefix_steps hn hsvc hs).trans hc,
    hr, ha, hcl, he, hown, ht, hf, ho⟩

/-- Forget entry resources to recover the existing internal growth outcome. -/
theorem tierCAllocatorResourceOom_growth [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {old : Option (BitVec 64 × Nat × List (BitVec 8))} {request : Nat} {s0 sf : State}
    (ho : TierCAllocatorResourceOom J γ tp brkStart b ivs old request s0 sf) :
    NestedOuterGrowthOom request b.peakCount s0 sf := by
  obtain ⟨sc, hc, hr, _, _, he, _, _, _, ho⟩ := ho
  refine ⟨sc, hc, hr, ?_, ho⟩
  cases old with
  | none => exact Or.inl he
  | some old => exact Or.inr ⟨he.1, he.2.2⟩

/-- Remember entry ownership directly from SepWP's framed precondition.
This does not strengthen the allocator premise or require a terminal-state
heap invariant. The real suffix is supplied by the same execution witness. -/
theorem tierCAllocator_capture_oom_entry [RlpTierCHeapPlaced]
    {P : Program} {target : BitVec 64} {s0 : State} {pre : SepProp}
    {post : State → SepProp → Prop} {request peak : Nat} {entry : Prop}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hcapture : ∀ R, s0.mem ⊨ pre ∗ R → entry)
    (h : SepWP P target s0 pre post
      (fun sf => ⌜MallocngOomCond Syscall.standard request peak s0 sf⌝)) :
    SepWP P target s0 pre post
      (fun sf => ⌜entry ∧
        Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) s0 sf ∧
        sf.status = .OutOfMemory ∧
        MallocngOomCond Syscall.standard request peak s0 sf⌝) := by
  unfold SepWP at h ⊢
  intro R hm hcl
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with hret | ⟨hst, hoom⟩
  · exact Or.inl hret
  · simp only [satisfies_pure_sepConj] at hoom ⊢
    exact Or.inr ⟨hst, ⟨hcapture R hm, nestedAllocator_prefix_steps hn hsvc hs,
      hst, hoom.1⟩, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
