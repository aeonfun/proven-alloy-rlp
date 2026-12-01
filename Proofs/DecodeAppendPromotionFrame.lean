module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendProtNone
public import ProofLib.MallocngBridge
import all Arm64.Trusted.Spec.SepLogic
import all Arm64.Trusted.Spec.Hoare

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- An exact physical/ghost frame chosen from the actual call precondition. -/
def appendExactHeap (h : Heap) : SepProp := ⟨fun k => k = h⟩

theorem appendExactHeap_matches {h : Heap} {m : Memory} (hh : m ⊨ appendExactHeap h) :
    h.Matches m := by
  rcases SepProp.satisfies_iff.mp hh with ⟨k, hk, hm⟩
  change k = h at hk
  subst k
  exact hm

/-- Actual framed ownership, including bytes not named by the caller's frame
assertion, prevents inaccessible bytes outside the callee footprint becoming RW. -/
theorem append_frame_protNone_upgrade {P : SepProp} {hp hr : Heap} {initial after : Memory}
    {S : BitVec 64 → Prop} (hP : HeapPnIn P S) (hh : P.holds hp)
    (hm : (hp.union hr).Matches initial) (hrf : hr.Matches after)
    (hcf : ((hp.union hr).complement initial).Matches after) :
    ∀ a, initial.perm a = some Perm.protNone → after.perm a = some Perm.rw → S a := by
  intro a hpn hrw
  cases hc : hp.phys a with
  | some c => exact hP hp hh a c hc (append_match_protNone (Heap.Matches.of_union_left hm) hpn hc)
  | none =>
    cases hd : hr.phys a with
    | none =>
      have he : (hp.union hr).phys a = none := by simp [Heap.union, hc, hd]
      have hf := append_complement_protNone hcf hpn he
      simp [hrw, Perm.rw, Perm.protNone] at hf
    | some c =>
      have he : (hp.union hr).phys a = some c := by simp [Heap.union, hc, hd]
      have hkind := append_match_protNone hm hpn he
      simp only [Heap.Matches] at hrf
      have hcf := hrf.1 a c hd
      rcases hkind with ⟨v, rfl⟩ | rfl
      · simp [hrw, Perm.rw, Perm.protNone] at hcf
      · simp [hrw, Perm.rw, Perm.protNone] at hcf

/-- Keep the original postcondition and the exact source-frame matches when
removing the extra complement used by the proof. -/
theorem append_restore_exact_frame {Q R : SepProp} {hr hc : Heap} {m : Memory}
    (hR : R.holds hr) (h : m ⊨ Q ∗ (appendExactHeap hr ∗ appendExactHeap hc)) :
    (m ⊨ Q ∗ R) ∧ hr.Matches m ∧ hc.Matches m := by
  have hrm := appendExactHeap_matches (Satisfies.of_sep_left (Satisfies.of_sep_right h))
  have hcm := appendExactHeap_matches (Satisfies.of_sep_right (Satisfies.of_sep_right h))
  have he : appendExactHeap hr ⊢ R := by
    rw [SepProp.entails_iff]
    intro k hk
    change k = hr at hk
    subst k
    exact hR
  have h' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left he)) h
  rw [← sepConj_assoc] at h'
  exact ⟨Satisfies.of_sep_left h', hrm, hcm⟩

/-- A real framed subroutine proof can be strengthened with pointwise
PROT_NONE promotion information. The exact source heap and its complement are
chosen from the actual entry memory. This theorem does not posit a memory
layout, successful allocation, a trace, or an allocator axiom. -/
theorem append_subroutine_protNone_trace {α : Type} {P : Program} {entry : BitVec 64}
    {spec : Spec α} (hcall : subroutine_ok P entry spec)
    (x : α) (R : SepProp) (s0 : State) (S : BitVec 64 → Prop)
    (hsupport : HeapPnIn (spec.pre x s0) S)
    (hpc : s0.pc = entry) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ spec.pre x s0 ∗ R) (hsp : s0.spAligned = true)
    (hcl : P.CodeLoaded s0.mem) :
    ∃ sf, Steps P s0 sf ∧ SubroutineOutcome spec x R s0 sf ∧
      (∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw → S a) := by
  rcases SepProp.satisfies_iff.mp hpre with ⟨h, hh, hm⟩
  rcases SepProp.holds_sepConj_iff.mp hh with ⟨hp, hr, hd, rfl, hhp, hhr⟩
  let hc := (hp.union hr).complement s0.mem
  have hdc : (hp.union hr).Disjoint hc := Heap.disjoint_complement _ _
  have hdparts := (Heap.disjoint_union_left hd).mp hdc
  have hdf : hp.Disjoint (hr.union hc) := (Heap.disjoint_union_right hdparts.2).mpr ⟨hd, hdparts.1⟩
  let F := appendExactHeap hr ∗ appendExactHeap hc
  have hframe : F.holds (hr.union hc) := by
    apply SepProp.holds_sepConj_iff.mpr
    exact ⟨hr, hc, hdparts.2, rfl, rfl, rfl⟩
  have hpre' : s0.mem ⊨ spec.pre x s0 ∗ F := by
    apply SepProp.satisfies_iff.mpr
    refine ⟨hp.union (hr.union hc), ?_, ?_⟩
    · exact SepProp.holds_sepConj_iff.mpr ⟨hp, hr.union hc, hdf, rfl, hhp, hframe⟩
    · rw [← Heap.union_assoc]
      exact Heap.Matches.union hm (Heap.Matches.complement _ _)
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hcall x F s0 hpc hrun hpre' hsp hcl
  have restore (Q : SepProp) (hq : sf.mem ⊨ Q ∗ F) :
      (sf.mem ⊨ Q ∗ R) ∧
        (∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw → S a) := by
    have hh := append_restore_exact_frame hhr hq
    exact ⟨hh.1, append_frame_protNone_upgrade hsupport hhp hm hh.2.1 hh.2.2⟩
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hr, hcc, hq⟩ | ⟨hp, hq⟩ | ⟨code, he, hq⟩ | ⟨ho, hq⟩
  · have hf := restore _ hq
    exact ⟨Or.inl ⟨hr, hcc, hf.1⟩, hf.2⟩
  · have hf := restore _ hq
    exact ⟨Or.inr (Or.inl ⟨hp, hf.1⟩), hf.2⟩
  · have hf := restore _ hq
    exact ⟨Or.inr (Or.inr (Or.inl ⟨code, he, hf.1⟩)), hf.2⟩
  · have hf := restore _ hq
    exact ⟨Or.inr (Or.inr (Or.inr ⟨ho, hf.1⟩)), hf.2⟩

end CaseStudies.AlloyRlp.Proofs
