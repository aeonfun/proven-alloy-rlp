module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEmptyConvert
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix
import all CaseStudies.AlloyRlp.Proofs.HeapBytesConvert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

def heapEmptyPC37 [RlpHeapPlaced] : Program := heapPC37.withSvc noSyscalls
def heapEmptyPC60 [RlpHeapPlaced] : Program := heapPC60.withSvc noSyscalls

gen_placed_fnOffs heapEmptyPC37 heapLib37 heapBytesPromotableVecCharSyms
  heapBytesPromotableVecSyms_eq heapBytesPromotableVecSyms_fresh
gen_placed_fnOffs heapEmptyPC60 heapLib60 heapBytesMemmoveCharSyms
  heapBytesMemmoveSyms_eq heapBytesMemmoveSyms_fresh

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (block, count) in #[(37, 28), (60, 74)] do
    for suffix in #["base"] ++ (List.range count).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let source := ns ++ Name.mkSimple (s!"heapPC{block}_rebase_fetch_" ++ suffix)
      let target := ns ++ Name.mkSimple (s!"heapEmptyPC{block}_rebase_fetch_" ++ suffix)
      if !((← getEnv).contains source) then continue
      liftTermElabM do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc
            #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs]
          let value ← mkLambdaFVars xs prf
          addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })

theorem heapEmptyPC38_pairStep_0x3c [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl38.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 60#64) (hrun : s.status = .Running)
    (hnext : SepWP (heapEmptyPC38.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5) (heapPl38.ρ "bytes::bytes::PROMOTABLE_EVEN_VTABLE")).setPC
        (b + 68#64)) P post oom) :
    SepWP (heapEmptyPC38.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry := { off := 60, kind := .adrpHi21, sym := "bytes::bytes::PROMOTABLE_EVEN_VTABLE" }
  have ht : heapLib38.text.target heapPl38 r = heapPl38.ρ "bytes::bytes::PROMOTABLE_EVEN_VTABLE" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib38, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable38.text rfl rfl
    (by decide) (show heapLib38.text.relocAt? 60 = some r by decide)
    (show (heapLib38.text.wordAt 60).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl38.base)
      heap38_code_eq heap38_tree_size heapPlaceable38 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl38.base)
      heap38_code_eq heap38_tree_size heapPlaceable38 (by decide)
  · simpa only [ht] using hnext

/- Reinstantiate the already checked instruction proofs under noSyscalls.
The kernel rechecks each complete proof term. The real standard-handler
execution and mapping preservation are recovered by execution lifting. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`heapBytes_fromExactVec, `heapBytes_memmoveSelf,
     `heapBytes_promotableToVec, `heapBytes_intoExactVec]
  let renamed := leaves.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple (n.getString!.replace "heapBytes_" "heapBytes_pure_"))
  let programs := [(``heapPC38, ``heapEmptyPC38), (``heapPC39, ``heapEmptyPC39),
    (``heapPC37, ``heapEmptyPC37), (``heapPC60, ``heapEmptyPC60)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``MultiPlacedLib.subroutine_ok_of_block then
        some (mkApp (.const ``heapU8Svc_subroutine_of_block us) (mkConst ``noSyscalls))
      else if let some (_, target) := (programs ++ renamed).find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns &&
          [37, 38, 39, 60].any (fun i => n.getString!.startsWith s!"heapPC{i}_") then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "heapPC" "heapEmptyPC")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected checked instruction proof"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
