module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel
public import VerifiedLibraries.Musl.Proofs.MemOps

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches heap 14 alloyRlpHeapMultiLib RlpHeapPlaced 51 rebase rho sub [0 → 200]
def heapEncodeU64CharSyms := sym_chars_of% heapProg14
theorem heapEncodeU64Syms_eq : heapLib14.text.symbols = toStringSymbols heapEncodeU64CharSyms := rfl
theorem heapEncodeU64Syms_fresh : allFreshCharSymbols heapEncodeU64CharSyms = true := by decide
gen_placed_fnOffs heapPC14 heapLib14 heapEncodeU64CharSyms heapEncodeU64Syms_eq heapEncodeU64Syms_fresh

def heapPurePC14 [RlpHeapPlaced] : Program := heapPC14.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 51).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("heapPC14_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapPurePC14_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let value ← mkLambdaFVars xs
          (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
        addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })

@[simp, arm64_norm, wp_norm] theorem heapEncodeU64_marker_address [RlpHeapPlaced] :
    heapPl14.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = heapMpl.base 63 := by
  have h : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpHeapMultiLib.blocks = some (63, 0) := by decide
  simp [heapPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapEncodeU64_malloc_address [RlpHeapPlaced] :
    heapPl14.ρ "malloc" = heapMpl.base 44 := by
  have h : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
  simp [heapPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapEncodeU64_memcpy_address [RlpHeapPlaced] :
    heapPl14.ρ "memcpy" = heapMpl.base 41 := by
  have h : lookupBlockSym "memcpy" alloyRlpHeapMultiLib.blocks = some (41, 0) := by decide
  simp [heapPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

/-- The real extracted memcpy starts with the complete stock 99-instruction body.
Its final padding word is outside that body. -/
theorem heapEncodeU64_memcpy_words [RlpHeapPlaced] :
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41 (svc := noSyscalls)).hasWords
      (heapMpl.base 41) VerifiedLibraries.Musl.memcpySymWords := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := alloyRlpHeapMultiLib) (mpl := heapMpl) (i := 41) (fo := 0)
    (ws := VerifiedLibraries.Musl.memcpySymWords) (R := [])
    (X := fun _ => none) (svc := noSyscalls)
    (by decide) RlpHeapPlaced.placeable (by decide)
  simpa [patchRelocs, VerifiedLibraries.Musl.memcpySymWords, List.zipIdx_cons] using h.1

theorem heapEncodeU64_pure_memcpy [RlpHeapPlaced] :
    subroutine_ok (heapPurePC14.rebase heapPl14.base (fun _ => none)) (heapMpl.base 41)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpySpec) := by
  have h := VerifiedLibraries.Musl.stdMemcpy_ok_of_hasWords
    (alloyRlpHeapMultiLib.blockProgram heapMpl 41 (svc := noSyscalls)) (heapMpl.base 41)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _)
    heapEncodeU64_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpHeapMultiLib.withCodeLoaded heapMpl ProofLib.StdStartup.stdMemcpySpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact heapU8Svc_subroutine_of_block noSyscalls (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl

end CaseStudies.AlloyRlp.Proofs
