module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapModel
public import CaseStudies.AlloyRlp.Proofs.HeapPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

class RlpTierCHeapPlaced where
  mpl : MultiPlacement
  placeable : alloyRlpTierCHeapMultiLib.Placeable mpl

abbrev nestedMpl [RlpTierCHeapPlaced] := RlpTierCHeapPlaced.mpl
abbrev nestedErrorTableSym :=
  "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_vec_vec_u8"

gen_block_fetches nested 13 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 197 rebase rho sub [0 → 784]

def nestedVecCharSyms := sym_chars_of% nestedProg13
theorem nestedVecSyms_eq : nestedLib13.text.symbols = toStringSymbols nestedVecCharSyms := rfl
theorem nestedVecSyms_fresh : allFreshCharSymbols nestedVecCharSyms = true := by decide
gen_placed_fnOffs nestedPC13 nestedLib13 nestedVecCharSyms nestedVecSyms_eq nestedVecSyms_fresh

def nestedPurePC13 [RlpTierCHeapPlaced] : Program := nestedPC13.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 197).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("nestedPC13_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("nestedPurePC13_rebase_fetch_" ++ suffix)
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

theorem nestedPurePC13_pairStep_0x128 [RlpTierCHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = nestedPl13.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 296#64) (hrun : s.status = .Running)
    (hnext : SepWP (nestedPurePC13.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5)
        (nestedPl13.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_vec_vec_u8")).setPC
          (b + 304#64)) P post oom) :
    SepWP (nestedPurePC13.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 296
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_vec_vec_u8" }
  have ht : nestedLib13.text.target nestedPl13 r =
      nestedPl13.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_vec_vec_u8" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, nestedLib13, alloyRlpTierCHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpTierCHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair nestedPlaceable13.text rfl rfl
    (by decide) (show nestedLib13.text.relocAt? 296 = some r by decide)
    (show (nestedLib13.text.wordAt 296).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := nestedPl13.base)
      nested13_code_eq nested13_tree_size nestedPlaceable13 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := nestedPl13.base)
      nested13_code_eq nested13_tree_size nestedPlaceable13 (by decide)
  · simpa only [ht] using hnext


@[simp, arm64_norm, wp_norm] theorem nested_table_address [RlpTierCHeapPlaced] :
    nestedPl13.ρ nestedErrorTableSym = nestedMpl.ρ nestedErrorTableSym := by
  have h : lookupBlockSym nestedErrorTableSym alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [nestedPl13, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

def nestedDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpTierCHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym && d.sym != nestedErrorTableSym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d))

theorem nested_data (mpl : MultiPlacement) :
    tierCHeapLibraryData mpl =
      pointsToBytesRO (mpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        nestedDataFrame mpl := by
  simp [tierCHeapLibraryData, nestedDataFrame, alloyRlpTierCHeapMultiLib,
    alloyRlpTierCHeapData, heapAllocatorSymbols, nestedErrorTableSym, sepAll]
  ac_rfl

theorem nested_table_length : alloyRlpTierCHeapPlacedData5.length = 80 := by decide

end CaseStudies.AlloyRlp.Proofs
