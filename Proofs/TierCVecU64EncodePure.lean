module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeEmptyReturn
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeCalls
public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64Encode
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeLength
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeCalls
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeEmptyReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedPurePC14 [RlpTierCHeapPlaced] : Program := nestedPC14.withSvc noSyscalls

/- Kernel-rechecked noSyscalls variants of the actual encoder paths.
Lifting supplies VM preservation; stock allocator execution stays separate. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 235).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedPC14_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedPurePC14_rebase_fetch_" ++ suffix)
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
    [`tierCVecU64_encode_enter, `tierCVecU64_encode_empty_enter, `tierCVecU64_encode_empty_return,
     `tierCVecU64_encode_length_step, `tierCVecU64_encode_length_loop,
     `tierCVecU64_encode_copy_request, `tierCVecU64_encode_length_enter, `tierCVecU64_encode_output_request]
  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let helpers :=
    [(``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedPC14 then some (.const ``nestedPurePC14 us)
      else if n == ``nestedPC40 then some (.const ``nestedPurePC40 us)
      else if n == ``nestedOuter_alloc_marker_ok then some (.const ``pure_nestedOuter_alloc_marker_ok us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC14_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC14_" "nestedPurePC14_")) us)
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
