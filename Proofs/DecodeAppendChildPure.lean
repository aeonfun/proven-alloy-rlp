module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastItem
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastError
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendItem
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendBigEndian
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendInteger
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendIntegerDecode
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastPrefix
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastDecode
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendPush
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAdvancePush
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastItem
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFastError
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/- Each generated declaration is an ordinary kernel-checked proof of the
same machine instructions at the no-syscall supervisor. The final execution
lift supplies actual permissions across stores and calls. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let suffixes := ["appendCore_small_item","appendCore_be_step","appendCore_be_loop","appendCore_narrow_enter","appendCore_wide_decode","appendCore_advance_to_push","appendCore_wide_list","appendCore_narrow_decode","appendCore_integer_prefix","appendCore_to_slow","appendCore_digits_decode","appendCore_integer_decode","appendCore_push","appendCore_advance_push","appendCore_integer_item","appendCore_item_zero","appendCore_item_81_noncanonical","appendCore_item_leading_zero","appendCore_return_tag","appendCore_return_error"]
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

end CaseStudies.AlloyRlp.Proofs
