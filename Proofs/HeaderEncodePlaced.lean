module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.NonHeapMemcpy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 29 alloyRlpMultiLib RlpPlaced 58 rebase rho sub [0 → 228]
def headerEncodeCharSyms := sym_chars_of% rlpProg29
theorem headerEncodeSyms_eq : rlpLib29.text.symbols = toStringSymbols headerEncodeCharSyms := rfl
theorem headerEncodeSyms_fresh : allFreshCharSymbols headerEncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC29 rlpLib29 headerEncodeCharSyms headerEncodeSyms_eq headerEncodeSyms_fresh

theorem rlp_memcpy_words [RlpPlaced] :
    (alloyRlpMultiLib.blockProgram rlpMpl 38).hasWords (rlpMpl.base 38)
      VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpMultiLib) (mpl := rlpMpl) (i := 38) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := Syscall.standard)
    (by decide) RlpPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

theorem rlp_memcpy_any [RlpPlaced] (P : Program) (hext : ∀ pc, P.externAt? pc = none)
    (hsvc : P.svc = execSyscall := by rfl) :
    subroutine_ok P (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec) := by
  have h := nonHeapMemcpy_ok_of_hasWords
    (alloyRlpMultiLib.blockProgram rlpMpl 38) (rlpMpl.base 38)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _)
    rlp_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl hext (hsvc := hsvc)

theorem rlp_memcpy_cross [RlpPlaced] :
    subroutine_ok (rlpPC29.rebase rlpPl29.base (fun _ => none)) (rlpMpl.base 38)
      (alloyRlpMultiLib.withCodeLoaded rlpMpl nonHeapMemcpySpec) :=
  rlp_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem headerEncode_memcpy_address [RlpPlaced] :
    rlpPl29.ρ "memcpy" = rlpMpl.base 38 := by
  have h : lookupBlockSym "memcpy" alloyRlpMultiLib.blocks = some (38, 0) := by decide
  simp [rlpPl29, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
