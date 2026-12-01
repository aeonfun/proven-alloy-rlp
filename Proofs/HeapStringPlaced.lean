module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapUtf8

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches heap 6 alloyRlpHeapMultiLib RlpHeapPlaced 136 rebase rho sub [0 → 540]
gen_block_fetches heap 10 alloyRlpHeapMultiLib RlpHeapPlaced 59 rebase rho sub [0 → 232]

def heapStringCharSyms := sym_chars_of% heapProg10
theorem heapStringSyms_eq : heapLib10.text.symbols = toStringSymbols heapStringCharSyms := rfl
theorem heapStringSyms_fresh : allFreshCharSymbols heapStringCharSyms = true := by decide
gen_placed_fnOffs heapPC10 heapLib10 heapStringCharSyms heapStringSyms_eq heapStringSyms_fresh

def heapDecodeStrCharSyms := sym_chars_of% heapProg6
theorem heapDecodeStrSyms_eq : heapLib6.text.symbols = toStringSymbols heapDecodeStrCharSyms := rfl
theorem heapDecodeStrSyms_fresh : allFreshCharSymbols heapDecodeStrCharSyms = true := by decide
gen_placed_fnOffs heapPC6 heapLib6 heapDecodeStrCharSyms heapDecodeStrSyms_eq heapDecodeStrSyms_fresh

def heapSvcPC6 (svc : State → State) [RlpHeapPlaced] : Program := heapPC6.withSvc svc

def heapPurePC6 [RlpHeapPlaced] : Program := heapPC6.withSvc noSyscalls
def heapPurePC10 [RlpHeapPlaced] : Program := heapPC10.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (block, words) in [(6, 136), (10, 59)] do
    for suffix in #["base"] ++ (List.range words).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let source := ns ++ Name.mkSimple (s!"heapPC{block}_rebase_fetch_" ++ suffix)
      let target := ns ++ Name.mkSimple (s!"heapPurePC{block}_rebase_fetch_" ++ suffix)
      if !((← getEnv).contains source) then continue
      liftTermElabM do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc
            #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let value ← mkLambdaFVars xs (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
          addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 136).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("heapPC6_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapSvcPC6_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[lhs.getArg! 0, svc, lhs.getArg! 1]
          let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs]
          let value ← mkLambdaFVars (#[svc] ++ xs) prf
          addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })

@[simp, arm64_norm, wp_norm] theorem heapString_decodeStr_address [RlpHeapPlaced] :
    heapPl10.ρ "<alloy_rlp::header::Header>::decode_str" = heapPl6.base := by
  have hl : lookupBlockSym "<alloy_rlp::header::Header>::decode_str"
      alloyRlpHeapMultiLib.blocks = some (6, 0) := by decide
  simp [heapPl10, heapPl6, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem heapString_decodeStr_call [RlpHeapPlaced] :
    heapPl10.base + 44#64 +
      (heapPl10.ρ "<alloy_rlp::header::Header>::decode_str" - heapPl10.base - 44#64) =
      heapPl6.base := by
  rw [heapString_decodeStr_address]
  bv_lin

@[simp, arm64_norm, wp_norm] theorem heapString_table_address [RlpHeapPlaced] :
    heapPl10.ρ heapErrorTableSym = heapMpl.ρ heapErrorTableSym := by
  have hl : lookupBlockSym heapErrorTableSym alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

theorem heapPurePC10_pairStep_0x40 [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl10.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 64#64) (hrun : s.status = .Running)
    (hnext : SepWP (heapPurePC10.rebase b X) tgt
      ((s.writeReg64 (.gpr 9#5)
        (heapPl10.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec")).setPC
          (b + 72#64)) P post oom) :
    SepWP (heapPurePC10.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 64
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" }
  have ht : heapLib10.text.target heapPl10 r =
      heapPl10.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib10, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable10.text rfl rfl
    (by decide) (show heapLib10.text.relocAt? 64 = some r by decide)
    (show (heapLib10.text.wordAt 64).extractLsb' 0 5 = 9#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl10.base)
      heap10_code_eq heap10_tree_size heapPlaceable10 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl10.base)
      heap10_code_eq heap10_tree_size heapPlaceable10 (by decide)
  · simpa only [ht] using hnext

end CaseStudies.AlloyRlp.Proofs
