module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthCalls
public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64Length
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedPurePC17 [RlpTierCHeapPlaced] : Program := nestedPC17.withSvc noSyscalls

/- The loop, copy/free call setup, marker and epilogue are checked at the
no-syscall service so executions can later recover exact heap/process metadata.
The actual allocator and memcpy executions remain separate obligations. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 57).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedPC17_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedPurePC17_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let value ← mkLambdaFVars xs
          (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
        addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })
  let leaves : List Name :=
    [`tierCVecU64_length_step, `tierCVecU64_length_loop, `tierCVecU64_length_return,
     `tierCVecU64_length_enter, `tierCVecU64_length_copy_request,
     `tierCVecU64_length_loop_enter, `tierCVecU64_length_free_request, `tierCVecU64_length_empty]
  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let helpers :=
    [(``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedPC17 then some (.const ``nestedPurePC17 us)
      else if n == ``nestedPC40 then some (.const ``nestedPurePC40 us)
      else if n == ``nestedOuter_alloc_marker_ok then some (.const ``pure_nestedOuter_alloc_marker_ok us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC17_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC17_" "nestedPurePC17_")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem: {source}"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
