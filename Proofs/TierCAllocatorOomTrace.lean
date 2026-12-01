module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorEntryTrace
public import ProofLib.Hoare.Safety

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- A real terminal allocator execution segment. Both the prefix to the exact
stock malloc/realloc entry and the suffix from that entry to the OOM state
are instructions of the original hook-free, standard-handler image. -/
def NestedAllocatorOomTrace [RlpTierCHeapPlaced] (s0 sf : State) : Prop :=
  ∃ request peak : Nat, ∃ sc : State,
    Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = nestedMpl.base 22 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = nestedMpl.base 30 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) sc sf ∧
    sf.status = .OutOfMemory ∧
    MallocngOomCond Syscall.standard request peak sc sf

/-- Forgetting the stronger resource witness recovers the already checked
terminal trace used by the complete original decoder compositions. -/
theorem tierCAllocatorResourceOom_trace [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {old : Option (BitVec 64 × Nat × List (BitVec 8))} {request : Nat} {s0 sf : State}
    (ho : TierCAllocatorResourceOom J γ tp brkStart b ivs old request s0 sf) :
    NestedAllocatorOomTrace s0 sf := by
  obtain ⟨sc, hc, hr, _, _, he, _, ht, hf, ho⟩ := ho
  refine ⟨request, b.peakCount, sc, hc, hr, ?_, ht, hf, ho⟩
  cases old with
  | none => exact Or.inl he
  | some old => exact Or.inr ⟨he.1, he.2.2⟩

/-- Determinism locates the reached stock entry before the actual terminal
state. A running stock entry cannot occur after terminal OOM on the trace. -/
theorem nestedAllocatorOomTrace_of_execution [RlpTierCHeapPlaced]
    {P : Program} {s0 sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps P s0 sf) (hf : sf.status = .OutOfMemory)
    (ho : ∃ request peak : Nat, NestedOuterGrowthOom request peak s0 sf) :
    NestedAllocatorOomTrace s0 sf := by
  obtain ⟨request, peak, sc, hsc, hrun, hentry, hoom⟩ := ho
  have hsf := nestedAllocator_prefix_steps hn hsvc hs
  have htail : Steps (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 0) sc sf := by
    rcases ProofLib.Steps.compare hsc hsf with htail | hback
    · exact htail
    · cases hback with
      | refl => simp_all
      | step hstep _ =>
        have hrunning := Arm64.Step.status_running hstep
        simp_all
  exact ⟨request, peak, sc, hsc, hrun, hentry, htail, hf, hoom⟩

/-- Expose the real allocator suffix already guaranteed by SepWP's execution
semantics, keeping the precondition, return post and every spatial frame.
This is an internal strengthening, not a reviewed terminal outcome. -/
theorem tierCAllocator_refine_oom_trace [RlpTierCHeapPlaced]
    {P : Program} {target : BitVec 64} {s0 : State} {pre : SepProp}
    {post : State → SepProp → Prop}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (h : SepWP P target s0 pre post
      (fun sf => ⌜∃ request peak : Nat, NestedOuterGrowthOom request peak s0 sf⌝)) :
    SepWP P target s0 pre post (fun sf => ⌜NestedAllocatorOomTrace s0 sf⌝) := by
  unfold SepWP at h ⊢
  intro R hm hcl
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with hret | ⟨hst, hoom⟩
  · exact Or.inl hret
  · simp only [satisfies_pure_sepConj] at hoom ⊢
    exact Or.inr ⟨hst, nestedAllocatorOomTrace_of_execution hn hsvc hs hst hoom.1, hoom.2⟩

/-- The complete original u64 decoder with actual stock allocator suffixes
available for the remaining physical-conservation and permission proofs. -/
theorem tierCVecU64_decode_all_reviewed_trace [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜NestedAllocatorOomTrace s0 sf⌝) :=
  tierCAllocator_refine_oom_trace
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (tierCVecU64_decode_all_reviewed_post hAlloc h bytes initial m s0 hpc hrun hsp hcl)

/-- The same exact execution strengthening for every original nested input. -/
theorem nestedVec_decode_all_reviewed_trace [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := nestedHeapSpec nestedMpl ctx bytes initial (decodeVecVecU8Result bytes)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜NestedAllocatorOomTrace s0 sf⌝) :=
  tierCAllocator_refine_oom_trace
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    (nestedVec_decode_all_reviewed_post hAlloc h bytes initial m s0 hpc hrun hsp hcl)

end CaseStudies.AlloyRlp.Proofs
