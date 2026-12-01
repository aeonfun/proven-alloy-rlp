module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches heap 13 alloyRlpHeapMultiLib RlpHeapPlaced 116 rebase rho sub [0 → 460]

def heapBytesEncodeCharSyms := sym_chars_of% heapProg13
theorem heapBytesEncodeSyms_eq : heapLib13.text.symbols =
    toStringSymbols heapBytesEncodeCharSyms := rfl
theorem heapBytesEncodeSyms_fresh : allFreshCharSymbols heapBytesEncodeCharSyms = true := by decide
gen_placed_fnOffs heapPC13 heapLib13 heapBytesEncodeCharSyms heapBytesEncodeSyms_eq heapBytesEncodeSyms_fresh

def heapPurePC13 [RlpHeapPlaced] : Program := heapPC13.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 116).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("heapPC13_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapPurePC13_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs]
        let value ← mkLambdaFVars xs prf
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := [], type, value })

@[simp, arm64_norm, wp_norm] theorem heapBytesEncode_malloc_address [RlpHeapPlaced] :
    heapPl13.ρ "malloc" = heapMpl.base 44 := by
  have h : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
  simp [heapPl13, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytesEncode_marker_address [RlpHeapPlaced] :
    heapPl13.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = heapPl63.base := by
  have h : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpHeapMultiLib.blocks = some (63, 0) := by decide
  simp [heapPl13, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, heapPl63]

@[simp, arm64_norm, wp_norm] theorem heapBytesEncode_call [RlpHeapPlaced]
    (off target : BitVec 64) :
    heapPl13.base + off + (target - heapPl13.base - off) = target := by bv_arith

end CaseStudies.AlloyRlp.Proofs
