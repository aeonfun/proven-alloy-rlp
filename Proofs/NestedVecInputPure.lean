module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputStore
import all CaseStudies.AlloyRlp.Proofs.NestedVecInputCalls
import all CaseStudies.AlloyRlp.Proofs.NestedVecInputStore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/- Recheck the same real instructions at noSyscalls. Stock malloc and memcpy
are subsequently invoked through their actual execution theorems. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`nestedInput_outer_enter, `nestedInput_outer_resume, `nestedInput_child_enter,
     `nestedInput_copy_request, `nestedInput_child_store, `nestedInput_child_empty,
     `nestedInput_return]
  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let helpers :=
    [(``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedPC9 then some (.const ``nestedPurePC9 us)
      else if n == ``nestedPC40 then some (.const ``nestedPurePC40 us)
      else if n == ``nestedOuter_alloc_marker_ok then some (.const ``pure_nestedOuter_alloc_marker_ok us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC9_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC9_" "nestedPurePC9_")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected checked theorem: {source}"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
