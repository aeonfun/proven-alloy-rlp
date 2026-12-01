module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFallbackResult
import all CaseStudies.AlloyRlp.Proofs.NestedChildScalarErrors
import all CaseStudies.AlloyRlp.Proofs.NestedChildFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/- Kernel-recheck the allocation-free error dispatch and actual outlined BL
at noSyscalls. The helper theorem is already service-parametric and remains
the same checked real scalar block; no allocating proof is translated. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`nestedChild_item_zero_error, `nestedChild_item_besu_error,
     `nestedChild_fallback_enter, `nestedChild_fallback_call]
  let renamed := leaves.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple (n.getString!.replace "nestedChild_" "pure_nestedChild_"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedChildPC10 then some (.const ``nestedChildPurePC10 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedChildPC10_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "nestedChildPC10_" "nestedChildPurePC10_")) us)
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
