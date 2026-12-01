module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced
public import VerifiedLibraries.Musl.Proofs.MemOps
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

theorem tierCHeap_memcpy_words [RlpTierCHeapPlaced] :
    (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 19).hasWords (nestedMpl.base 19)
      VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpTierCHeapMultiLib) (mpl := nestedMpl) (i := 19) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := Syscall.standard)
    (by decide) RlpTierCHeapPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

theorem tierCHeap_memcpy_any [RlpTierCHeapPlaced] (P : Program) (hext : ∀ pc, P.externAt? pc = none)
    (hsvc : P.svc = execSyscall := by rfl) :
    subroutine_ok P (nestedMpl.base 19)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl ProofLib.StdStartup.stdMemcpySpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpy_ok_of_hasWords
    (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 19) (nestedMpl.base 19)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _) tierCHeap_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl ProofLib.StdStartup.stdMemcpySpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl hext (hsvc := hsvc)

/-- The borrowed source variant copies every input byte into owned heap
storage while preserving the original read-only slice and process metadata. -/
theorem tierCHeap_memcpyRO_any [RlpTierCHeapPlaced] (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = execSyscall := by rfl) :
    subroutine_ok P (nestedMpl.base 19)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl ProofLib.StdStartup.stdMemcpyROSpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpyRO_ok_of_hasWords
    (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 19) (nestedMpl.base 19)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _) tierCHeap_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl ProofLib.StdStartup.stdMemcpyROSpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl hext (hsvc := hsvc)

/- The stock memcpy contains no SVC instruction. Service-parametric transport
lets a complete Rust/copy prefix be lifted with exact VM preservation. -/
theorem tierCHeap_memcpyRO_svc [RlpTierCHeapPlaced] (svc : State → State) (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = svc) :
    subroutine_ok P (nestedMpl.base 19)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl ProofLib.StdStartup.stdMemcpyROSpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpyRO_ok_of_hasWords
    (alloyRlpTierCHeapMultiLib.blockProgram nestedMpl 19 (svc := svc)) (nestedMpl.base 19)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _) tierCHeap_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl ProofLib.StdStartup.stdMemcpyROSpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact heapU8Svc_subroutine_of_block svc (by decide) hcl hext (hsvc := hsvc)


end CaseStudies.AlloyRlp.Proofs
