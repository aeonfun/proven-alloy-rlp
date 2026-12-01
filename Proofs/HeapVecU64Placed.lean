module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches heap 11 alloyRlpHeapMultiLib RlpHeapPlaced 205 rebase rho sub [0 → 816]

def heapVecU64CharSyms := sym_chars_of% heapProg11
theorem heapVecU64Syms_eq : heapLib11.text.symbols = toStringSymbols heapVecU64CharSyms := rfl
theorem heapVecU64Syms_fresh : allFreshCharSymbols heapVecU64CharSyms = true := by decide
gen_placed_fnOffs heapPC11 heapLib11 heapVecU64CharSyms heapVecU64Syms_eq heapVecU64Syms_fresh

def heapPurePC11 [RlpHeapPlaced] : Program := heapPC11.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 205).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("heapPC11_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("heapPurePC11_rebase_fetch_" ++ suffix)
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

theorem heapPurePC11_pairStep_0x120 [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl11.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 288#64) (hrun : s.status = .Running)
    (hnext : SepWP (heapPurePC11.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5)
        (heapPl11.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec")).setPC
          (b + 296#64)) P post oom) :
    SepWP (heapPurePC11.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 288
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" }
  have ht : heapLib11.text.target heapPl11 r =
      heapPl11.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib11, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable11.text rfl rfl
    (by decide) (show heapLib11.text.relocAt? 288 = some r by decide)
    (show (heapLib11.text.wordAt 288).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl11.base)
      heap11_code_eq heap11_tree_size heapPlaceable11 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl11.base)
      heap11_code_eq heap11_tree_size heapPlaceable11 (by decide)
  · simpa only [ht] using hnext


@[simp, arm64_norm, wp_norm] theorem heap64_table_address [RlpHeapPlaced] :
    heapPl11.ρ heapErrorTableSym = heapMpl.ρ heapErrorTableSym := by
  have h : lookupBlockSym heapErrorTableSym alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl11, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

end CaseStudies.AlloyRlp.Proofs
