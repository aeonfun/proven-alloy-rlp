module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix
import all CaseStudies.AlloyRlp.Proofs.HeaderRawRuntime
import all CaseStudies.AlloyRlp.Proofs.HeaderRawAllocPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib

def rawPurePC40 [RlpRawPlaced] : Program := rawPC40.withSvc noSyscalls

/- The allocator request prefixes contain only CPU instructions and the
compiler marker's RET. Reinstantiate the already checked proofs with
noSyscalls, then use the standard execution lift to recover VM preservation.
Malloc/free are never translated or executed by this pure program. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs.Raw
  for suffix in ["base", "0x0"] do
    let source := ns ++ Name.mkSimple ("rawPC40_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("rawPurePC40_rebase_fetch_" ++ suffix)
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
  let helpers :=
    [(``MultiPlacedLib.sepWP_of_other_block, ``Proofs.heapU8Svc_other_block),
     (``MultiPlacedLib.sepWP_call_block, ``Proofs.heapU8Svc_call_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``Proofs.heapU8Svc_subroutine_of_block)]
  let renamed := [(``raw_marker_ok, ns ++ `raw_pure_marker_ok),
    (``raw_first_request_small, ns ++ `raw_pure_first_request_small),
    (``raw_first_request_large, ns ++ `raw_pure_first_request_large),
    (``raw_output_request, ns ++ `raw_pure_output_request)]
  let programs := [(``rawPC16, ``rawPurePC16), (``rawPC40, ``rawPurePC40)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := (programs ++ renamed).find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns &&
          [16, 40].any (fun i => n.getString!.startsWith s!"rawPC{i}_rebase_fetch_") then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "rawPC" "rawPurePC")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs.Raw
