module

public import CaseStudies.AlloyRlp.Proofs.NestedChildEntry
public import CaseStudies.AlloyRlp.Proofs.NestedChildLoopReturn
public import CaseStudies.AlloyRlp.Proofs.NestedChildItemGrow
import all CaseStudies.AlloyRlp.Proofs.NestedChildItem
import all CaseStudies.AlloyRlp.Proofs.NestedChildLoop
import all CaseStudies.AlloyRlp.Proofs.NestedChildReturn
import all CaseStudies.AlloyRlp.Proofs.NestedChildEntry
import all CaseStudies.AlloyRlp.Proofs.NestedChildLoopReturn
import all CaseStudies.AlloyRlp.Proofs.NestedChildItemGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/- Kernel-recheck only the actual allocation-free child segments. This
supplies exact VM preservation; real stock allocating calls keep standard SVC. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`nestedChild_item, `nestedChild_loop, `nestedChild_loop_of_decode,
     `nestedChild_return, `nestedChild_shortList_enter, `nestedChild_loop_return,
     `nestedChild_item_grow, `nestedChild_grow_push]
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
