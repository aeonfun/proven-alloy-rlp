module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import ProofLib.GenPlacedFetches
public import ProofLib.Placed.Multi
public import ProofLib.SepLogic.Entry
public import ProofLib.SepLogic.WP.StepsProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

class RlpHeapPlaced where
  mpl : MultiPlacement
  placeable : alloyRlpHeapMultiLib.Placeable mpl

abbrev heapMpl [RlpHeapPlaced] := RlpHeapPlaced.mpl

gen_block_fetches heap 12 alloyRlpHeapMultiLib RlpHeapPlaced 183 rebase rho sub [0 → 728]

def heapVecU8CharSyms := sym_chars_of% heapProg12
theorem heapVecU8Syms_eq : heapLib12.text.symbols = toStringSymbols heapVecU8CharSyms := rfl
theorem heapVecU8Syms_fresh : allFreshCharSymbols heapVecU8CharSyms = true := by decide
gen_placed_fnOffs heapPC12 heapLib12 heapVecU8CharSyms heapVecU8Syms_eq heapVecU8Syms_fresh

def heapPurePC12 [RlpHeapPlaced] : Program := heapPC12.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 183).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("heapPC12_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("heapPurePC12_rebase_fetch_" ++ suffix)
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

theorem heapPurePC12_pairStep_0x108 [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl12.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 264#64) (hrun : s.status = .Running)
    (hnext : SepWP (heapPurePC12.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5)
        (heapPl12.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec")).setPC
          (b + 272#64)) P post oom) :
    SepWP (heapPurePC12.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 264
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" }
  have ht : heapLib12.text.target heapPl12 r =
      heapPl12.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib12, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable12.text rfl rfl
    (by decide) (show heapLib12.text.relocAt? 264 = some r by decide)
    (show (heapLib12.text.wordAt 264).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl12.base)
      heap12_code_eq heap12_tree_size heapPlaceable12 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl12.base)
      heap12_code_eq heap12_tree_size heapPlaceable12 (by decide)
  · simpa only [ht] using hnext

abbrev heapErrorTableSym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec"

def heapDataRest (mpl : MultiPlacement) : SepProp :=
  sepAll (((alloyRlpHeapMultiLib.data.drop 2).filter fun d =>
    !heapAllocatorSymbols.contains d.sym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d))

def heapDataFrame (mpl : MultiPlacement) : SepProp :=
  pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lanon.0") alloyRlpHeapPlacedData0 ∗
    heapDataRest mpl

theorem heap_data (mpl : MultiPlacement) :
    heapLibraryData mpl =
      pointsToBytesRO (mpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
        heapDataFrame mpl := by
  change
    (pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lanon.0") alloyRlpHeapPlacedData0 ∗
      (pointsToBytesRO (mpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗ heapDataRest mpl)) =
    pointsToBytesRO (mpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
      (pointsToBytesRO (mpl.ρ "alloy_rlp_verified:.rodata..Lanon.0") alloyRlpHeapPlacedData0 ∗
        heapDataRest mpl)
  ac_rfl

@[simp, arm64_norm, wp_norm] theorem heap_table_address [RlpHeapPlaced] :
    heapPl12.ρ heapErrorTableSym = heapMpl.ρ heapErrorTableSym := by
  have h : lookupBlockSym heapErrorTableSym alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl12, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

theorem heap_table_length : alloyRlpHeapPlacedData1.length = 80 := by decide

end CaseStudies.AlloyRlp.Proofs
