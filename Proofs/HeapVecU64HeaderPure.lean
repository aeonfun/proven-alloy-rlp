module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Entry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryTwo
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryThree
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntrySix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntrySeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntryEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntry
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/- Recheck the successful scalar paths at the no-syscall service. This adds
no hook or semantic assumption; the actual instruction proof terms, including
both word-load and byte-accumulation paths, are checked again by the kernel.
Only the real outer-header paths occur in these prefixes. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`heapVecU64_shortList_enter, `heapVecU64_longList_one_enter,
     `heapVecU64_longList_two_enter, `heapVecU64_longList_three_enter,
     `heapVecU64_longList_four_enter, `heapVecU64_longList_five_enter,
     `heapVecU64_longList_six_enter, `heapVecU64_longList_seven_enter,
     `heapVecU64_longList_eight_enter, `heapVecU64_longList_enter,
     `heapVecU64_list_enter]
  let renamed := leaves.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple (n.getString!.replace "heapVecU64_" "heapVecU64_pure_"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC11 then some (.const ``heapPurePC11 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC11_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC11_" "heapPurePC11_")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem: {source}"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
