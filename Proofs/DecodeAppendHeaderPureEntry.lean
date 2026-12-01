module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendEntry
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry1
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry2
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry3
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry4
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry5
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry6
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry7
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry8
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let suffixes := ["appendCore_shortList_enter","appendCore_longList_1_enter","appendCore_longList_2_enter","appendCore_longList_3_enter","appendCore_longList_4_enter","appendCore_longList_5_enter","appendCore_longList_6_enter","appendCore_longList_7_enter","appendCore_longList_8_enter","appendCore_longList_enter","appendCore_list_enter"]
  let names := suffixes.map fun s => (ns ++ Name.mkSimple s,
    ns ++ Name.mkSimple (s ++ "_pure"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``tchPC0 then some (.const ``tchPurePC0 us)
      else if let some (_, target) := names.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "tchPC0_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC0_" "tchPurePC0_")) us)
      else none
    | _ => none
  for (source, target) in names do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })
  modifyEnv fun env => ProofLib.ProgramReflection.fnEntryExt.addEntry env {
    sym := "alloy_rlp::decode::decode_append::<u64>"
    codeConst := ``tchPurePC0
    decPrefix := ``tchPurePC0
    fnOffLemma := ``tchPurePC0_fnOff_0x0
    off := 0
    sizeBytes := 0
    placed := true }

end CaseStudies.AlloyRlp.Proofs
