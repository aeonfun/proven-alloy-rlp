module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeader
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongAll
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeader
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongAll
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong2
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong3
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong4
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong5
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong6
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong7
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLong8

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/- Kernel-checked reinstantiations of the nonallocating long-header proofs
at the no-syscall supervisor; the whole-wrapper lift recovers permission and
process accounting for their actual machine executions. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let suffixes := ["long_truncated", "long_zero", "long_one_small", "long_one_payload",
    "shortList_truncated"] ++ (List.range 7).map (fun n => "long_" ++ toString (n + 2) ++ "_error") ++
    ["long_field_error"]
  let renamed := suffixes.map fun suffix =>
    (ns ++ Name.mkSimple ("appendCore_" ++ suffix),
      ns ++ Name.mkSimple ("appendCore_" ++ suffix ++ "_pure"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``tchPC0 then some (.const ``tchPurePC0 us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "tchPC0_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC0_" "tchPurePC0_")) us)
      else none
    | _ => none
  for suffix in suffixes do
    let source := ns ++ Name.mkSimple ("appendCore_" ++ suffix)
    let target := ns ++ Name.mkSimple ("appendCore_" ++ suffix ++ "_pure")
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem: {source}"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
