module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.NestedChildPure
import all CaseStudies.AlloyRlp.Proofs.NestedChildLongOne
import all CaseStudies.AlloyRlp.Proofs.NestedChildLongTwo
import all CaseStudies.AlloyRlp.Proofs.NestedChildLongWidths
import all CaseStudies.AlloyRlp.Proofs.NestedChildLongEntry
import all CaseStudies.AlloyRlp.Proofs.NestedChildHeaderEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/- Recheck the actual allocation-free header parser at noSyscalls. This
permits exact VM preservation when composing it before real stock allocation;
no allocator block or allocating continuation is translated. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`nestedChild_longList_one_enter, `nestedChild_longList_two_enter,
     `nestedChild_longList_three_enter, `nestedChild_longList_four_enter,
     `nestedChild_longList_five_enter, `nestedChild_longList_six_enter,
     `nestedChild_longList_seven_enter, `nestedChild_longList_eight_enter,
     `nestedChild_longList_enter, `nestedChild_list_enter]
  let renamed := ((`nestedChild_shortList_enter, `pure_nestedChild_shortList_enter) ::
    leaves.map fun n => (n, Name.mkSimple (n.getString!.replace "nestedChild_" "pure_nestedChild_"))).map
      fun (a, b) => (ns ++ a, ns ++ b)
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
  for leaf in leaves do
    let source := ns ++ leaf
    let target := ns ++ Name.mkSimple (leaf.getString!.replace "nestedChild_" "pure_nestedChild_")
    let .thmInfo ci ← getConstInfo source | throwError "expected checked theorem: {source}"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
