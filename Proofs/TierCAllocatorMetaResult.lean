module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Open the actual returned concrete core to expose full successor WF and
the returned slot's geometry/freshness. The slot is in the real successor's
reserved partition; no independent pointer validity premise is needed. -/
theorem tierCAllocatorMetaInitializedPost_model [RlpTierCHeapPlaced]
    {s0 sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Q R : SepProp}
    (hp : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q)
    (hm : sf.mem ⊨ Q ∗ R) :
    ∃ after : MallocngSt,
      MallocngWFInflight (inflight + 1) (nestedMpl.base 20) brkStart sf.brk b.liveCost b.peakCost after ∧
      ivsf = dynamicRootRegions after ∧ TierCAllocatorMetaCallerPreserved st after ∧
      after.groups = st.groups ∧ after.liveMap = st.liveMap ∧
      after.reservedMetas = sf.readReg64 .x0 :: st.reservedMetas ∧
      (sf.readReg64 .x0 ≠ 0#64 ∧ 4096 ≤ (sf.readReg64 .x0).toNat ∧
        (sf.readReg64 .x0).toNat % 8 = 0 ∧ (sf.readReg64 .x0).toNat + 40 ≤ 2^48 ∧
        sf.readReg64 .x0 ∉ st.reservedMetas) ∧
      (∀ g ∈ st.groups, 0 < g.maplen → DisjointRegions (sf.readReg64 .x0) 40 g.mem (g.maplen * 4096)) := by
  obtain ⟨after, hstable, hivs, _, hg, hl, hr, _, _, _, _, _, _, he⟩ := hp
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hmCore : sf.mem ⊨ MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk
      b.liveCost b.peakCost after ∗
      (stackFrame s0 144 ∗ ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ R) :=
    Satisfies.of_entails hm (Entails.trans (sepConj_mono_left he) (by dsimp only [A]; sep_entail))
  have hc := Satisfies.of_sep_left hmCore
  simp only [MallocngCoreStInflightA, satisfies_pure_sepConj] at hc
  have hw := hc.1
  have hmRes : sf.readReg64 .x0 ∈ after.reservedMetas := by rw [hr]; exact List.mem_cons_self
  have hmAll : sf.readReg64 .x0 ∈ allMetaSlots after :=
    (hw.free_bump_metas_wf.2.2.2.2.2 _).mp (List.mem_append_right _ hmRes)
  obtain ⟨hne, hlo, hal, hfit, hdisj, _, _⟩ := (mem_allMetaSlots_props hw).1 _ hmAll
  have hnd := (List.nodup_append.mp hw.free_bump_metas_wf.2.2.2.2.1).2.1
  rw [hr, List.nodup_cons] at hnd
  exact ⟨after, hw, hivs, hstable, hg, hl, hr, ⟨hne, hlo, hal, hfit, hnd.1⟩,
    by simpa only [hg] using hdisj⟩

/-- The exact current successor covers every actually mapped byte after a
complete metadata return, using original static/current coverage and the
proved no-orphan transition. No historic mapping envelope is accumulated. -/
theorem tierCAllocatorMetaInitializedPost_mapped [RlpTierCHeapPlaced]
    {h : HeapContext} {s0 sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Q : SepProp}
    (hp : tierCAllocatorMetaInitializedPost s0 inflight γ brkStart b ivs st errno ivsf sf Q)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    ∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a := by
  obtain ⟨after, _, hivs, _, _, _, _, _, _, _, _, _, hno, _⟩ := hp
  rw [hivs]
  intro a hm
  by_cases hold : (s0.mem.perm a).mapped = true
  · obtain ⟨iv, hiv, hin⟩ := hmapped a hold
    rcases List.mem_append.mp hiv with hs | hd
    · exact ⟨iv, List.mem_append_left _ hs, hin⟩
    · exact ⟨(hno a hm (Or.inr ⟨iv, hd, hin⟩)).choose,
        List.mem_append_right _ (hno a hm (Or.inr ⟨iv, hd, hin⟩)).choose_spec.1,
        (hno a hm (Or.inr ⟨iv, hd, hin⟩)).choose_spec.2⟩
  · have hf : (s0.mem.perm a).mapped = false := Bool.eq_false_iff.mpr hold
    obtain ⟨iv, hiv, hin⟩ := hno a hm (Or.inl hf)
    exact ⟨iv, List.mem_append_right _ hiv, hin⟩

end CaseStudies.AlloyRlp.Proofs
