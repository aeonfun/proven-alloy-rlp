module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocRequests
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Grow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishResume
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def heapPurePC7 [RlpHeapPlaced] : Program := heapPC7.withSvc noSyscalls
def heapPurePC8 [RlpHeapPlaced] : Program := heapPC8.withSvc noSyscalls

/- Recheck only the actual non-syscall growth instructions under noSyscalls.
These are ordinary kernel-checked proof terms over unchanged instruction
bytes and relocations. The real malloc/realloc calls retain standard SVC.
Lifting these executions supplies VM preservation for environment reindexing. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (block, words) in [(7, 26), (8, 64)] do
    for suffix in #["base"] ++ (List.range words).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let source := ns ++ Name.mkSimple (s!"heapPC{block}_rebase_fetch_" ++ suffix)
      let target := ns ++ Name.mkSimple (s!"heapPurePC{block}_rebase_fetch_" ++ suffix)
      if !((← getEnv).contains source) then continue
      liftTermElabM do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc
            #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let value ← mkLambdaFVars xs
            (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
          addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })
  let leaves : List Name :=
    [`heapVecU64_grow_enter, `heapVecU64_grow_return,
     `heapVecU64_finish_alloc_enter, `heapVecU64_finish_realloc_enter,
     `heapVecU64_finish_marker_request, `heapVecU64_finish_ok,
     `heapVecU64_finish_to_malloc]
  let renamed := leaves.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple (n.getString!.replace "heapVecU64_" "heapVecU64_pure_"))
  let helpers :=
    [(``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let programs := [(``heapPC7, ``heapPurePC7), (``heapPC8, ``heapPurePC8),
    (``heapPC63, ``heapPurePC63)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if n == ``heapVecU8_alloc_marker_ok then
        some (.const ``heapVecU8_pure_alloc_marker_ok us)
      else if let some (_, target) := (programs ++ renamed).find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns &&
          [7, 8, 63].any (fun i => n.getString!.startsWith s!"heapPC{i}_rebase_fetch_") then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "heapPC" "heapPurePC")) us)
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
