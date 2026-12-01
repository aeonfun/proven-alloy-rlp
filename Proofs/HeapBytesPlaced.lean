module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

/-! Fetches for the actual Bytes decoder. The generated object is read unchanged. -/
gen_block_fetches heap 9 alloyRlpHeapMultiLib RlpHeapPlaced 142 rebase rho sub [0 → 564]

def heapBytesCharSyms := sym_chars_of% heapProg9
theorem heapBytesSyms_eq : heapLib9.text.symbols = toStringSymbols heapBytesCharSyms := rfl
theorem heapBytesSyms_fresh : allFreshCharSymbols heapBytesCharSyms = true := by decide
gen_placed_fnOffs heapPC9 heapLib9 heapBytesCharSyms heapBytesSyms_eq heapBytesSyms_fresh

def heapPurePC9 [RlpHeapPlaced] : Program := heapPC9.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 142).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("heapPC9_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("heapPurePC9_rebase_fetch_" ++ suffix)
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

@[simp, arm64_norm, wp_norm] theorem heapBytes_table_address [RlpHeapPlaced] :
    heapPl9.ρ heapErrorTableSym = heapMpl.ρ heapErrorTableSym := by
  have h : lookupBlockSym heapErrorTableSym alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
