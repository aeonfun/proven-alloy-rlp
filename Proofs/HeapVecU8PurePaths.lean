module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Entry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8LongEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8FallbackItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/- Reinstantiate the already checked nonallocating instruction proofs with
the existing no-syscall fetch lemmas. Lean checks each resulting proof term.
This does not postulate allocator behavior or override any instruction.
A complete no-syscall path can subsequently be lifted to the real program,
recovering permissions, physical memory and the original allocator frame. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let names : List Name :=
    [`heapVecU8_shortList_enter, `heapVecU8_longList_one_enter,
     `heapVecU8_longList_enter, `heapVecU8_list_enter,
     `heapVecU8_item_zero_error, `heapVecU8_item_besu_error,
     `heapVecU8_cleanup_empty, `heapVecU8_error_return,
     `heapVecU8_fallback_enter, `heapVecU8_fallback_item,
     `heapVecU8_item_slow_error, `heapVecU8_item_error]
  let renamed := names.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple (n.getString!.replace "heapVecU8_" "heapVecU8_pure_"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC12 then some (.const ``heapPurePC12 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC12_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC12_" "heapPurePC12_")) us)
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

end CaseStudies.AlloyRlp.Proofs
