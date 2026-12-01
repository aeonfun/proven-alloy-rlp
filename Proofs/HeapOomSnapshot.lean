module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom
public import ProofLib.SepLogic.Region
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Preserve a pure snapshot of actual entry ownership on an OOM outcome.
The assertion is witnessed in the real initial memory and includes the
caller frame. It does not assert ownership survives the failing allocation. -/
theorem heap_sepWP_oom_snapshot {P : Program} {target : BitVec 64} {s0 : State}
    {pre owned rest : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (h : SepWP P target s0 pre post oom) (he : pre ⊢ owned ∗ rest) :
    SepWP P target s0 pre post
      (fun sf => ⌜∃ R : SepProp, s0.mem ⊨ owned ∗ R⌝ ∗ oom sf) := by
  unfold SepWP at h ⊢
  intro R hm hcl
  have hsnapshot : ∃ F : SepProp, s0.mem ⊨ owned ∗ F := by
    refine ⟨rest ∗ R, ?_⟩
    have hh := Satisfies.mono (sepConj_mono_left he) hm
    simpa only [sepConj_assoc] using hh
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with hr | ⟨hst, ho⟩
  · exact Or.inl hr
  · refine Or.inr ⟨hst, ?_⟩
    simpa only [sepConj_assoc, satisfies_pure_sepConj] using And.intro hsnapshot ho

/-- Record any fact obtained from the actual entry ownership, including the
heap environment indexed by the cumulative live and historical peak budget. -/
theorem heap_sepWP_oom_fact {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {φ : Prop} (h : SepWP P target s0 pre post oom)
    (hφ : ∀ R : SepProp, (s0.mem ⊨ pre ∗ R) → φ) :
    SepWP P target s0 pre post (fun sf => ⌜φ⌝ ∗ oom sf) := by
  unfold SepWP at h ⊢
  intro R hm hcl
  have hf := hφ R hm
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with hr | ⟨hst, ho⟩
  · exact Or.inl hr
  · refine Or.inr ⟨hst, ?_⟩
    simpa only [sepConj_assoc, satisfies_pure_sepConj] using And.intro hf ho

theorem heap_satisfies_left {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  rw [sepConj_comm P Q] at h
  exact Satisfies.drop_left h

/-- Inspect actual precondition ownership inside a proof, without adding any
caller assumption or changing the allowed outcomes. -/
theorem heap_sepWP_with_pre {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (h : (s0.mem ⊨ pre) → SepWP P target s0 pre post oom) :
    SepWP P target s0 pre post oom := by
  unfold SepWP at h ⊢
  intro R hm
  exact h (heap_satisfies_left hm) R hm

end CaseStudies.AlloyRlp.Proofs
