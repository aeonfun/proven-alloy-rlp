module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeCalls
import all CaseStudies.AlloyRlp.Proofs.NestedVecEncode
import all CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLength
import all CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLengthCalls
import all CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLengthChild
import all CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLengthLoop
import all CaseStudies.AlloyRlp.Proofs.NestedVecEncodeCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedPurePC15 [RlpTierCHeapPlaced] : Program := nestedPC15.withSvc noSyscalls

/- Kernel-rechecked noSyscalls variants of the actual encoder paths.
Lifting supplies VM preservation; stock allocator execution stays separate. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 319).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedPC15_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedPurePC15_rebase_fetch_" ++ suffix)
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
    [`nestedVec_encode_enter,
     `nestedVec_encode_length_byte,
     `nestedVec_encode_length_bytes,
     `nestedVec_encode_length_child_enter,
     `nestedVec_encode_length_child_finish,
     `nestedVec_encode_length_child_empty,
     `nestedVec_encode_length_child,
     `nestedVec_encode_length_loop,
     `nestedVec_encode_length_begin,
     `nestedVec_encode_output_request,
     `nestedVec_encode_output_empty_request]
  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let helpers :=
    [(``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedPC15 then some (.const ``nestedPurePC15 us)
      else if n == ``nestedPC40 then some (.const ``nestedPurePC40 us)
      else if n == ``nestedOuter_alloc_marker_ok then some (.const ``pure_nestedOuter_alloc_marker_ok us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC15_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC15_" "nestedPurePC15_")) us)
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
