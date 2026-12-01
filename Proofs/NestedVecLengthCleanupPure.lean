module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthCleanup
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthPure
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/- Recheck the actual cleanup request/advance instructions with noSyscalls.
Real free calls still use the standard handler and hAlloc. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`nestedVec_length_cleanup_enter, `nestedVec_length_child_free_request,
     `nestedVec_length_child_free_resume, `nestedVec_length_child_free_empty,
     `nestedVec_length_outer_free_request]
  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedPC18 then some (.const ``nestedPurePC18 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC18_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC18_" "nestedPurePC18_")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
