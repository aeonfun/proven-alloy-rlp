module

public import ProofLib.Disproof.ModelBuilder
public import ProofLib.Placed.Transfer

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof

/-! Construct simultaneously loaded code images while retaining arbitrary
separating resources outside those images. No relocation validity is required:
this is a memory-construction theorem, not an entry correctness theorem. -/

def CodeImageSeparated (p q : Program) : Prop :=
  p.base.toNat + p.code.length ≤ q.base.toNat ∨
  q.base.toNat + q.code.length ≤ p.base.toNat

private theorem loaded_after_code_overlay {p q : Program} {m : Memory}
    (hp : p.CodeLoaded m) (hq : q.base.toNat + q.code.length ≤ 2 ^ 64)
    (hsep : CodeImageSeparated p q) : p.CodeLoaded (loadCodeMem q m) := by
  refine Program.CodeLoaded.intro hp.aligned hp.no_wrap fun i hi => ?_
  let a := p.base + BitVec.ofNat 64 i
  have hi64 : i < 2 ^ 64 := by have := hp.no_wrap; omega
  have hsub : (a - p.base).toNat = i := by
    have he : a - p.base = BitVec.ofNat 64 i := by dsimp only [a]; bv_omega
    rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hin : InRegion p.base p.code.length a := by
    change (a - p.base).toNat < p.code.length
    rwa [hsub]
  have hout : ¬ InRegion q.base q.code.length a := by
    rcases hsep with h | h
    · exact not_inRegion_of_le h hq hin
    · intro hqIn
      exact not_inRegion_of_le h hp.no_wrap hqIn hin
  exact ⟨(loadCodeMem_read8_out hout).trans (hp.byte_eq i hi),
    (loadCodeMem_perm_out hout).trans (hp.perm_eq i hi),
    (loadCodeMem_isLazyFree_out hout).trans (hp.isLazyFree_eq i hi)⟩

/-- Overlay separated code images on fresh addresses, preserving the supplied
separation assertion and every cell outside the images. -/
theorem codeImages_with_frame (ps : List Program) (m : Memory) (P : SepProp)
    (hshape : ∀ p ∈ ps, p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2 ^ 64)
    (hsep : ps.Pairwise CodeImageSeparated) (hm : m ⊨ P)
    (hfresh : ∀ p ∈ ps, ∀ a, InRegion p.base p.code.length a → m.perm a = none) :
    ∃ m' : Memory, (∀ p ∈ ps, p.CodeLoaded m') ∧ m' ⊨ P ∧
      ∀ a, (∀ p ∈ ps, ¬ InRegion p.base p.code.length a) → m'.cells a = m.cells a := by
  induction ps with
  | nil => exact ⟨m, (by simp), hm, fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    obtain ⟨m1, hloaded, hP, houtside⟩ := ih
      (fun q hq => hshape q (List.mem_cons_of_mem p hq)) htail
      (fun q hq => hfresh q (List.mem_cons_of_mem p hq))
    have hfreshP : ∀ a, InRegion p.base p.code.length a → m1.perm a = none := by
      intro a ha
      have houts : ∀ q ∈ ps, ¬ InRegion q.base q.code.length a := by
        intro q hq
        rcases hhead q hq with h | h
        · exact not_inRegion_of_le h (hshape q (by simp [hq])).2 ha
        · intro hqin
          exact not_inRegion_of_le h (hshape p (by simp)).2 hqin ha
      have he : m1.perm a = m.perm a := by
        simp only [Memory.perm, houtside a houts]
      exact he.trans (hfresh p (by simp) a ha)
    refine ⟨loadCodeMem p m1, ?_, satisfies_loadCodeMem_of_perm_none hfreshP hP, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with he | hq
      · subst q
        exact codeLoaded_loadCodeMem m1 (hshape p (by simp)).1 (hshape p (by simp)).2
      · exact loaded_after_code_overlay (hloaded q hq) (hshape p (by simp)).2
          (Or.symm (hhead q hq))
    · intro a ha
      have hpOut := ha p (by simp)
      simp only [loadCodeMem, hpOut, ↓reduceDIte]
      exact houtside a (fun q hq => ha q (List.mem_cons_of_mem p hq))

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
