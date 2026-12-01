module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Canonical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

abbrev nestedChildMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches nestedChild 10 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 201 rebase rho sub [0 → 800]

def nestedChildVecCharSyms := sym_chars_of% nestedChildProg10
theorem nestedChildVecSyms_eq : nestedChildLib10.text.symbols = toStringSymbols nestedChildVecCharSyms := rfl
theorem nestedChildVecSyms_fresh : allFreshCharSymbols nestedChildVecCharSyms = true := by decide
gen_placed_fnOffs nestedChildPC10 nestedChildLib10 nestedChildVecCharSyms nestedChildVecSyms_eq nestedChildVecSyms_fresh

def nestedChildPurePC10 [RlpTierCHeapPlaced] : Program := nestedChildPC10.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 201).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("nestedChildPC10_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("nestedChildPurePC10_rebase_fetch_" ++ suffix)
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


end CaseStudies.AlloyRlp.Proofs
