module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FullItems
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64LoopReturn
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Inline
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadOne
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadTwo
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadThree
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadSix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadSeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64PayloadEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Items
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Push
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Item
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Loop
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Return
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64LoopReturn
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullByte
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullOne
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullTwo
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullThree
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullFour
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullFive
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullSix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullSeven
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullEight
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FullItems

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/- Recheck the successful scalar paths at the no-syscall service. This adds
no hook or semantic assumption; the actual instruction proof terms, including
both word-load and byte-accumulation paths, are checked again by the kernel.
The allocating calls themselves are outside these prefixes. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let leaves : List Name :=
    [`heapVecU64_inline_one,
     `heapVecU64_inline_payload_one,
     `heapVecU64_inline_payload_two,
     `heapVecU64_inline_payload_three,
     `heapVecU64_inline_payload_four,
     `heapVecU64_inline_payload_five,
     `heapVecU64_inline_payload_six,
     `heapVecU64_inline_payload_seven,
     `heapVecU64_inline_payload_eight,
     `heapVecU64_inline_of_decode,
     `heapVecU64_push,
     `heapVecU64_item_of_decode,
     `heapVecU64_loop,
     `heapVecU64_return,
     `heapVecU64_loop_return,
     `heapVecU64_full_one,
     `heapVecU64_full_payload_one,
     `heapVecU64_full_payload_two,
     `heapVecU64_full_payload_three,
     `heapVecU64_full_payload_four,
     `heapVecU64_full_payload_five,
     `heapVecU64_full_payload_six,
     `heapVecU64_full_payload_seven,
     `heapVecU64_full_payload_eight,
     `heapVecU64_full_of_decode]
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
