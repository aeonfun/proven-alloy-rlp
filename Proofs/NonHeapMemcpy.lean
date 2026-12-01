module

public import CaseStudies.AlloyRlp.Proofs.ProcessPreservation
public import VerifiedLibraries.Musl.Proofs.MemOps

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Process ProofLib ProofLib.StdStartup VerifiedLibraries.Musl
set_option maxRecDepth 200000

/-- Retain the memory-operation contract and all modeled non-heap process state. -/
def nonHeapMemcpySpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) where
  pre := stdMemcpySpec.pre
  post := fun (dst, src, bs) s0 sf =>
      SepProp.pure (sf.readReg64 .x0 = dst ∧ StdStatePreserved s0 sf ∧ NonHeapProcPreserved s0 sf) ∗
        ((dst ↦ₛ bs) ∗ (src ↦ₛ bs))

def nonHeapMemcpyROSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) where
  pre := stdMemcpyROSpec.pre
  post := fun (dst, src, bs) s0 sf =>
      SepProp.pure (sf.readReg64 .x0 = dst ∧ StdStatePreserved s0 sf ∧ NonHeapProcPreserved s0 sf) ∗
        ((dst ↦ₛ bs) ∗ (src ↦ᵣ bs))

private theorem memcpy_hasWords (base : BitVec 64) :
    (pureWordsProg base memcpySymWords).hasWords base memcpySymWords :=
  pureWordsProg_hasWords (by decide) (by
    change ((List.range memcpySymWords.length).all fun i =>
      (pureWordsProg 0#64 memcpySymWords).readWordOff (4 * i) == memcpySymWords[i]?) = true
    decide)

private theorem memcpy_neutral (base : BitVec 64) :
    (pureWordsProg base memcpySymWords).allInstrs processNeutral = true := by
  change (pureWordsProg 0#64 memcpySymWords).allInstrs processNeutral = true
  decide +kernel


theorem nonHeapMemcpy_ok_of_hasWords (P : Program) (base : BitVec 64)
    (hext : ∀ pc, P.externAt? pc = none) (hw : P.hasWords base memcpySymWords) :
    subroutine_ok P base nonHeapMemcpySpec := by
  have h0 := memcpy_codeAt_ok_sym (pureWordsProg base memcpySymWords) base (memcpy_hasWords base)
  have h1 := subroutine_ok_add_process h0 (memcpy_neutral base) (fun _ => rfl)
    (hpre := by intros; rfl) (hpost := by intros; rfl)
  have h2 := subroutine_ok_lift_pureWords_process h1
    (by change (pureWordsProg 0#64 memcpySymWords).allInstrs _ = true; decide)
    hw hext (h_ne := by decide) (h_pre_mem := by intros; rfl) (h_post_mem := by intros; rfl)
  refine subroutine_ok_refine_entails h2 ?_
  rintro ⟨dst, src, bs⟩ R s0 hpre
  simp only [nonHeapMemcpySpec, stdMemcpySpec, sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hlt⟩, hm⟩ := hpre
  refine ⟨(dst, src, BitVec.ofNat 64 bs.length, bs), ?_, fun sf => ?_⟩
  · simp only [memcpySymSpec, CType.MutSlice8, CType.ShrSlice8, CType.Bytes, CType.SliceLen,
      CType.SemType.valWf, sepConj_assoc, satisfies_pure_sepConj, BitVec.toNat_ofNat]
    exact ⟨⟨hx0, hx1, hx2, trivial, Nat.mod_eq_of_lt hlt⟩, hm⟩
  · dsimp only
    apply Entails.pure_left; intro hpf
    apply Entails.pure_left; intro hproc
    simp only [memcpySymSpec, nonHeapMemcpySpec, CType.MutSlice8, CType.ShrSlice8, CType.Bytes,
      pure_sepConj_pure_assoc]
    exact sepConj_mono_left (Entails.pure_mono fun h => ⟨h.2, hpf, hproc⟩)

theorem nonHeapMemcpyRO_ok_of_hasWords (P : Program) (base : BitVec 64)
    (hext : ∀ pc, P.externAt? pc = none) (hw : P.hasWords base memcpySymWords) :
    subroutine_ok P base nonHeapMemcpyROSpec := by
  have h0 := memcpyRO_codeAt_ok_sym (pureWordsProg base memcpySymWords) base (memcpy_hasWords base)
  have h1 := subroutine_ok_add_process h0 (memcpy_neutral base) (fun _ => rfl)
    (hpre := by intros; rfl) (hpost := by intros; rfl)
  have h2 := subroutine_ok_lift_pureWords_process h1
    (by change (pureWordsProg 0#64 memcpySymWords).allInstrs _ = true; decide)
    hw hext (h_ne := by decide) (h_pre_mem := by intros; rfl) (h_post_mem := by intros; rfl)
  refine subroutine_ok_refine_entails h2 ?_
  rintro ⟨dst, src, bs⟩ R s0 hpre
  simp only [nonHeapMemcpyROSpec, stdMemcpyROSpec, sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hlt⟩, hm⟩ := hpre
  refine ⟨(dst, src, BitVec.ofNat 64 bs.length, bs), ?_, fun sf => ?_⟩
  · simp only [memcpyROSymSpec, CType.MutSlice8, CType.Bytes, CType.SliceLen,
      CType.SemType.valWf, sepConj_assoc, satisfies_pure_sepConj, BitVec.toNat_ofNat, MuslRoSlice8]
    exact ⟨⟨hx0, hx1, hx2, trivial, Nat.mod_eq_of_lt hlt⟩, hm⟩
  · dsimp only
    apply Entails.pure_left; intro hpf
    apply Entails.pure_left; intro hproc
    simp only [memcpyROSymSpec, nonHeapMemcpyROSpec, CType.MutSlice8, CType.Bytes, MuslRoSlice8,
      pure_sepConj_pure_assoc]
    exact sepConj_mono_left (Entails.pure_mono fun h => ⟨h.2, hpf, hproc⟩)

end CaseStudies.AlloyRlp.Proofs
