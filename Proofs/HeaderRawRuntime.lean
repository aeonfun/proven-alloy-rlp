module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPlaced
public import VerifiedLibraries.Musl.Proofs.MemOps

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches raw 40 alloyRlpTierCHeapMultiLib RlpRawPlaced 1 rebase rho sub [0 → 0]

def rawMarkerCharSyms := sym_chars_of% rawProg40
theorem rawMarkerSyms_eq : rawLib40.text.symbols = toStringSymbols rawMarkerCharSyms := rfl
theorem rawMarkerSyms_fresh : allFreshCharSymbols rawMarkerCharSyms = true := by decide
gen_placed_fnOffs rawPC40 rawLib40 rawMarkerCharSyms rawMarkerSyms_eq rawMarkerSyms_fresh

def rawMarkerSpec : Spec Unit where
  pre := fun _ _ => emp
  post := fun _ s0 sf => ⌜sf = s0.setPC (s0.readReg64 .lr)⌝

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- The compiler's allocation marker is proved over its actual RET. -/
theorem raw_marker_ok [RlpRawPlaced] :
    subroutine_ok (rawPC40.rebase rawPl40.base (fun _ => none)) rawPl40.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl rawMarkerSpec) := by
  suffices ht : subroutine_ok (rawPC40.rebase rawPl40.base (fun _ => none))
      ((rawPC40.rebase rawPl40.base (fun _ => none)).fnAddr
        "__rustc::__rust_no_alloc_shim_is_unstable_v2")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl rawMarkerSpec) by
    simpa only [Program.fnAddr_rebase, rawPC40_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

/-- The unchanged stock memcpy instruction sequence occurs in the actual
Tier C heap image, with no extern hook or instruction override. -/
theorem raw_memcpy_words [RlpRawPlaced] :
    (alloyRlpTierCHeapMultiLib.blockProgram rawMpl 19).hasWords (rawMpl.base 19)
      VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpTierCHeapMultiLib) (mpl := rawMpl) (i := 19) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := Syscall.standard)
    (by decide) RlpRawPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

theorem raw_memcpy_any [RlpRawPlaced] (P : Program) (hext : ∀ pc, P.externAt? pc = none)
    (hsvc : P.svc = execSyscall := by rfl) :
    subroutine_ok P (rawMpl.base 19)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl ProofLib.StdStartup.stdMemcpySpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpy_ok_of_hasWords
    (alloyRlpTierCHeapMultiLib.blockProgram rawMpl 19) (rawMpl.base 19)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _) raw_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl ProofLib.StdStartup.stdMemcpySpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl hext (hsvc := hsvc)

end CaseStudies.AlloyRlp.Proofs.Raw
