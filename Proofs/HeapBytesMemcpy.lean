module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced
public import VerifiedLibraries.Musl.Proofs.MemOps

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- Every memcpy instruction in the decoder's actual padded block is the
reviewed stock musl sequence. The final padding word is not executed. -/
theorem heapBytes_memcpy_words [RlpHeapPlaced] :
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41
      (fun _ => none) (fun _ => none) noSyscalls).hasWords (heapMpl.base 41)
      VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpHeapMultiLib) (mpl := heapMpl) (i := 41) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := noSyscalls)
    (by decide) RlpHeapPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

/-- The actual heap-program memcpy accepts a read-only source. No writable
copy of input, hook, or abstract copy-function premise is introduced. -/
theorem heapBytes_memcpyRO_pure_cross [RlpHeapPlaced] :
    subroutine_ok (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapMpl.base 41)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpyROSpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpyRO_ok_of_hasWords
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41 (fun _ => none) (fun _ => none) noSyscalls)
    (heapMpl.base 41)
    (by intro pc; exact MultiPlacedLib.externAt?_blockProgram_none _ _ _ _)
    heapBytes_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpyROSpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block_hooks (j := 41) (by decide) hcl
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC9.rebase heapPl9.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)

@[simp, arm64_norm, wp_norm] theorem heapBytes_memcpy_address [RlpHeapPlaced] :
    heapPl9.ρ "memcpy" = heapMpl.base 41 := by
  have h : lookupBlockSym "memcpy" alloyRlpHeapMultiLib.blocks = some (41, 0) := by decide
  simp [heapPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytes_memcpy_call [RlpHeapPlaced] :
    heapPl9.base + 88#64 + (heapMpl.base 41 - heapPl9.base - 88#64) = heapMpl.base 41 := by bv_lin

end CaseStudies.AlloyRlp.Proofs
