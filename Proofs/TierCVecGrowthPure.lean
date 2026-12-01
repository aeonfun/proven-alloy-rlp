module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocEntries
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Wrapper
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix
import all CaseStudies.AlloyRlp.Proofs.NestedVecGrowth
import all CaseStudies.AlloyRlp.Proofs.NestedVecAllocRequests
import all CaseStudies.AlloyRlp.Proofs.NestedVecAllocEntries
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64Wrapper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedPurePC4 [RlpTierCHeapPlaced] : Program := nestedPC4.withSvc noSyscalls
def nestedPurePC5 [RlpTierCHeapPlaced] : Program := nestedPC5.withSvc noSyscalls
def nestedPurePC12 [RlpTierCHeapPlaced] : Program := nestedPC12.withSvc noSyscalls
def nestedPurePC40 [RlpTierCHeapPlaced] : Program := nestedPC40.withSvc noSyscalls
def nestedPurePC45 [RlpTierCHeapPlaced] : Program := nestedPC45.withSvc noSyscalls
def nestedPurePC46 [RlpTierCHeapPlaced] : Program := nestedPC46.withSvc noSyscalls

/- Recheck only actual allocation-free Tier C instructions. Lifting their
executions gives permission, physical-memory and break preservation without
postulating those properties of memory stores. The allocator entries lie
outside all these segments and retain standard syscall semantics. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (block, words) in [(4, 22), (5, 12), (12, 49), (40, 1), (45, 26), (46, 45)] do
    for suffix in #["base"] ++ (List.range words).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let source := ns ++ Name.mkSimple (s!"nestedPC{block}_rebase_fetch_" ++ suffix)
      let target := ns ++ Name.mkSimple (s!"nestedPurePC{block}_rebase_fetch_" ++ suffix)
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
    [`nestedOuter_grow_enter, `nestedOuter_grow_return,
     `nestedOuter_finish_realloc_enter, `nestedOuter_finish_alloc_enter,
     `nestedOuter_finish_ok, `nestedOuter_malloc_shim, `nestedOuter_realloc_shim,
     `nestedOuter_alloc_marker_ok, `nestedOuter_finish_marker_request,
     `nestedOuter_finish_to_malloc, `nestedOuter_finish_to_realloc,
     `tierCVecU64_wrapper_enter, `tierCVecU64_wrapper_return]
  let renamed := leaves.map fun n =>
    (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let programs := [(``nestedPC4, ``nestedPurePC4), (``nestedPC5, ``nestedPurePC5),
    (``nestedPC12, ``nestedPurePC12), (``nestedPC40, ``nestedPurePC40),
    (``nestedPC45, ``nestedPurePC45), (``nestedPC46, ``nestedPurePC46)]
  let helpers :=
    [(``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if let some (_, target) := (programs ++ renamed).find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns &&
          [4, 5, 12, 40, 45, 46].any (fun i => n.getString!.startsWith s!"nestedPC{i}_rebase_fetch_") then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC" "nestedPurePC")) us)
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
