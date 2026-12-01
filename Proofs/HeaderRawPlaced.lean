module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import ProofLib.GenPlacedFetches
public import ProofLib.Placed.Multi
public import ProofLib.SepLogic.Entry
public import ProofLib.SepLogic.WP.StepsProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

class RlpRawPlaced where
  mpl : MultiPlacement
  placeable : alloyRlpTierCHeapMultiLib.Placeable mpl

abbrev rawMpl [RlpRawPlaced] := RlpRawPlaced.mpl

gen_block_fetches raw 16 alloyRlpTierCHeapMultiLib RlpRawPlaced 472 rebase rho sub [0 → 1884]

def rawCharSyms := sym_chars_of% rawProg16
theorem rawSyms_eq : rawLib16.text.symbols = toStringSymbols rawCharSyms := rfl
theorem rawSyms_fresh : allFreshCharSymbols rawCharSyms = true := by decide
gen_placed_fnOffs rawPC16 rawLib16 rawCharSyms rawSyms_eq rawSyms_fresh

def rawPurePC16 [RlpRawPlaced] : Program := rawPC16.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs.Raw
  for suffix in #["base"] ++ (List.range 472).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("rawPC16_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("rawPurePC16_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains oldName) then continue
    liftTermElabM do
      let ci ← getConstInfo oldName
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let prog := lhs.getArg! 0
        let pc := lhs.getArg! 1
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[prog, mkConst ``noSyscalls, pc]
        let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst oldName) xs]
        let val ← mkLambdaFVars xs prf
        let typ ← inferType val
        addDecl (.thmDecl { name := newName, levelParams := [], type := typ, value := val })

end CaseStudies.AlloyRlp.Proofs.Raw
