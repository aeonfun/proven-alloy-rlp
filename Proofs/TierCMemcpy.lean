module

public import CaseStudies.AlloyRlp.Proofs.TierCPlaced
public import CaseStudies.AlloyRlp.Proofs.NonHeapMemcpy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem tc_memcpy_words [RlpTierCPlaced] :
    (alloyRlpTierCMultiLib.blockProgram tcMpl 12).hasWords (tcMpl.base 12)
      VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpTierCMultiLib) (mpl := tcMpl) (i := 12) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := Syscall.standard)
    (by decide) RlpTierCPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

theorem tc_memcpy_any [RlpTierCPlaced] (P : Program) (hext : ∀ pc, P.externAt? pc = none)
    (hsvc : P.svc = execSyscall := by rfl) :
    subroutine_ok P (tcMpl.base 12)
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpySpec) := by
  have h := nonHeapMemcpy_ok_of_hasWords
    (alloyRlpTierCMultiLib.blockProgram tcMpl 12) (tcMpl.base 12)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _) tc_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpySpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl hext (hsvc := hsvc)

end CaseStudies.AlloyRlp.Proofs
