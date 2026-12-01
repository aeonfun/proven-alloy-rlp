module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Placed
public import CaseStudies.AlloyRlp.Proofs.HeapU8Slow
public import CaseStudies.AlloyRlp.Proofs.U64Slow
public import ProofLib.MallocngBridge
public import ProofLib.Process.OracleEq
import all CaseStudies.AlloyRlp.Proofs.U64Slow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches heap 1 alloyRlpHeapMultiLib RlpHeapPlaced 142 rebase rho sub [0 → 564]

def heapU64SlowCharSyms := sym_chars_of% heapProg1
theorem heapU64SlowSyms_eq : heapLib1.text.symbols = toStringSymbols heapU64SlowCharSyms := rfl
theorem heapU64SlowSyms_fresh : allFreshCharSymbols heapU64SlowCharSyms = true := by decide
gen_placed_fnOffs heapPC1 heapLib1 heapU64SlowCharSyms heapU64SlowSyms_eq heapU64SlowSyms_fresh

theorem heap_u64Slow_code : heapLib1.text.code = rlpLib7.text.code := by decide
theorem heap_u64Slow_relocs : heapLib1.text.relocs =
    [{ off := 80, kind := .call26, sym := "memcpy" }] := by decide

@[simp, arm64_norm, wp_norm] theorem heapU64Slow_address [RlpHeapPlaced] (i : Nat) :
    (alloyRlpHeapMultiLib.blockPlacement heapMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<8>" = heapPl1.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<8>"
      alloyRlpHeapMultiLib.blocks = some (1, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl1]

/- Reinstantiate the existing instruction-level proof at the heap view's fetch
lemmas. This generates ordinary theorem declarations, checked by Lean's kernel;
it neither assumes a Tier A placement nor adds a runtime hook. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let replacements : List (Name × Name) :=
    [(`CaseStudies.AlloyRlp.Proofs.RlpPlaced, ``RlpHeapPlaced),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.mpl, ``RlpHeapPlaced.mpl),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.placeable, ``RlpHeapPlaced.placeable)] ++
    (["PC", "Pl", "Lib", "Prog", "Tree"].map fun part =>
      (ns ++ Name.mkSimple ("rlp" ++ part ++ "7"), ns ++ Name.mkSimple ("heap" ++ part ++ "1"))) ++
    [(`CaseStudies.AlloyRlp.Proofs.rlpMpl, ``heapMpl)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if let some (_, newName) := replacements.find? (fun p => p.1 == n) then
        some (.const newName us)
      else if n.getPrefix == ns && n.getString!.startsWith "rlpPC7_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "rlpPC7_" "heapPC1_")) us)
      else none
    | _ => none
  for (source, target) in [(`u64slow_empty, `heapU64Slow_empty), (`u64slow_cons, `heapU64Slow_cons)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := ns ++ target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem heapU64Slow_ok [RlpHeapPlaced] (bytes : List UInt8) :
    let prog := heapPC1.rebase heapPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<8>")
      (scalarFallbackSpec 8 bytes) := by
  cases bytes with
  | nil => exact heapU64Slow_empty
  | cons first tail => exact heapU64Slow_cons first tail


end CaseStudies.AlloyRlp.Proofs
