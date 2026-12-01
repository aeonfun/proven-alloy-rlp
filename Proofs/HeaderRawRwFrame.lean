module

public import CaseStudies.AlloyRlp.Proofs.HeapPhysical
public import ProofLib.SepLogic.WPFrozen
import ProofLib.SepLogic.Model
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

set_option allowUnsafeReducibility true in
attribute [local semireducible] Heap.union Heap.Matches Heap.complement in
/-- Completing a caller frame protects every original PROT_NONE byte not
owned by the callee, including lazy-free PROT_NONE bytes. -/
theorem raw_complete_frame_protNone (hp hr : Heap) (m0 mf : Memory)
    (hm0 : (hp.union hr).Matches m0)
    (hmf : (hr.union ((hp.union hr).complement m0)).Matches mf)
    (a : BitVec 64) (hpn : m0.perm a = some Perm.protNone)
    (hpa : hp.phys a = none) : mf.perm a = some Perm.protNone := by
  cases hra : hr.phys a with
  | some c =>
    have h0 := hm0.1 a c (by simp [Heap.union, hpa, hra])
    have hf := hmf.1 a c (by simp [Heap.union, hra])
    cases c <;> simp_all [Option.some.injEq, Perm.protNone, Perm.rw]
  | none =>
    cases hl : m0.isLazyFree a with
    | false =>
      exact (hmf.1 a (.protNone (m0.read8 a)) (by
        simp [Heap.union, Heap.complement, hpa, hra, hpn, hl, Perm.protNone, Perm.rw])).2.1
    | true =>
      exact hmf.1 a .protNoneLazy (by
        simp [Heap.union, Heap.complement, hpa, hra, hpn, hl, Perm.protNone, Perm.rw])

/-- Promotions of original PROT_NONE pages into RW memory are restricted
to these intervals. This states only this permission case: arbitrary input
memories may also contain other non-frozen protection combinations. -/
def RawProtNoneUpgrade (before after : Memory)
    (ivs : List (BitVec 64 × Nat)) : Prop :=
  ∀ a, before.perm a = some Perm.protNone → after.perm a = some Perm.rw →
    MallocngInIntervals ivs a

/-- Strengthen an existing execution with a permission-upgrade law by
running it with a complete, fixed caller frame. The argument covers the
terminal OOM branch as well as normal return; it does not assume a syscall
policy or that the allocator returned. `howner` is a fact about the exact
precondition's owned heap, not an additional decoder assumption. -/
theorem raw_wp_protNone_upgrade {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (ivs : List (BitVec 64 × Nat))
    (howner : ∀ hp : Heap, pre.holds hp → hp.Matches s0.mem →
      ∀ a, s0.mem.perm a = some Perm.protNone → hp.phys a ≠ none →
        MallocngInIntervals ivs a)
    (hex : SepWP P target s0 pre post oom) :
    SepWP P target s0 pre
      (fun sf Q => post sf Q ∧ RawProtNoneUpgrade s0.mem sf.mem ivs)
      (fun sf => ⌜RawProtNoneUpgrade s0.mem sf.mem ivs⌝ ∗ oom sf) := by
  classical
  unfold SepWP reaches_pc at hex ⊢
  intro R hm hcl
  obtain ⟨h, hpreR, hmatch⟩ := SepProp.satisfies_iff.mp hm
  obtain ⟨hp, hr, hd, rfl, hpre, hR⟩ := SepProp.holds_sepConj_iff.mp hpreR
  let hc := (hp.union hr).complement s0.mem
  let frame := hr.union hc
  let K : SepProp := ⟨fun h => h = frame⟩
  have hdAll := Heap.disjoint_complement (hp.union hr) s0.mem
  have hdParts := (Heap.disjoint_union_left hd).mp hdAll
  have hfull : s0.mem ⊨ pre ∗ K := by
    apply SepProp.satisfies_iff.mpr
    refine ⟨hp.union frame, SepProp.holds_sepConj_iff.mpr
      ⟨hp, frame, (Heap.disjoint_union_right hdParts.2).mpr ⟨hd, hdParts.1⟩,
        rfl, hpre, rfl⟩, ?_⟩
    rw [← Heap.union_assoc]
    exact Heap.Matches.union hmatch (Heap.Matches.complement _ _)
  have hdrop : K ⊢ R ∗ complementSep (pre ∗ R) s0.mem := by
    rw [SepProp.entails_iff]
    intro hh heq
    change hh = frame at heq
    subst hh
    apply SepProp.holds_sepConj_iff.mpr
    exact ⟨hr, hc, hdParts.2, rfl, hR,
      SepProp.holds_complementSep_iff.mpr
        ⟨hp.union hr, SepProp.holds_sepConj_iff.mpr ⟨hp, hr, hd, rfl, hpre, hR⟩,
          hmatch, rfl⟩⟩
  obtain ⟨sf, hs, hout⟩ := hex K hfull hcl
  have hupgrade (Q : SepProp) (hQ : sf.mem ⊨ Q ∗ K) :
      RawProtNoneUpgrade s0.mem sf.mem ivs := by
    have hk : sf.mem ⊨ K := Satisfies.of_sep_right hQ
    obtain ⟨hf, hK, hmf⟩ := SepProp.satisfies_iff.mp hk
    change hf = frame at hK
    subst hf
    intro a hpn hrw
    apply Classical.byContradiction
    intro hn
    have hpa : hp.phys a = none := by
      apply Classical.byContradiction
      intro he
      exact hn (howner hp hpre (Heap.Matches.of_union_left hmatch) a hpn he)
    have hpf := raw_complete_frame_protNone hp hr s0.mem sf.mem hmatch hmf a hpn hpa
    rw [hrw] at hpf
    contradiction
  have hstrip (Q : SepProp) (hQ : sf.mem ⊨ Q ∗ K) : sf.mem ⊨ Q ∗ R := by
    have hh := Satisfies.mono (sepConj_mono_right hdrop) hQ
    rw [← sepConj_assoc] at hh
    exact Satisfies.of_sep_left hh
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hpc, hrun, Q, hQ, hp⟩ | ⟨ho, hQ⟩
  · exact Or.inl ⟨hpc, hrun, Q, hstrip Q hQ, hp, hupgrade Q hQ⟩
  · right
    refine ⟨ho, ?_⟩
    change sf.mem ⊨ (⌜RawProtNoneUpgrade s0.mem sf.mem ivs⌝ ∗ oom sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨hupgrade (oom sf) hQ, hstrip (oom sf) hQ⟩

end CaseStudies.AlloyRlp.Proofs.Raw
