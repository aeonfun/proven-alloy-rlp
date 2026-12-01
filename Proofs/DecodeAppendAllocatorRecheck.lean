module

public import VerifiedLibraries.Mallocng.Proofs.InternalPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReallocResources
import all VerifiedLibraries.Mallocng.Proofs.Accounting
import all VerifiedLibraries.Mallocng.Proofs.AccountingHelpers
import all VerifiedLibraries.Mallocng.Proofs.AllocMetaHelpers
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Cost.GroupTable
import all VerifiedLibraries.Mallocng.Proofs.Cost.Reserve
import all VerifiedLibraries.Mallocng.Proofs.Cost.RootLen
import all VerifiedLibraries.Mallocng.Proofs.Cost.UsageBound
import all VerifiedLibraries.Mallocng.Proofs.Cost.UsageForest
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all VerifiedLibraries.Mallocng.Proofs.EnframeUserHelpers
import all VerifiedLibraries.Mallocng.Proofs.GetMetaHelpers
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all VerifiedLibraries.Mallocng.Proofs.Internal
import all VerifiedLibraries.Mallocng.Proofs.InternalPlaced
import all VerifiedLibraries.Mallocng.Proofs.LiveUserBandHelpers
import all VerifiedLibraries.Mallocng.Proofs.MallocLargeProof
import all VerifiedLibraries.Mallocng.Proofs.MemcpySym
import all VerifiedLibraries.Mallocng.Proofs.MemsetSym
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupHelpers1
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupHelpers2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupHelpers3
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage4
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage5
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6b
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaFullProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaFullStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaFullStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaHelpers1
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaHelpers2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotHelpers2
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotHelpers3
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedCode
import all VerifiedLibraries.Mallocng.Proofs.PlacedFetch0
import all VerifiedLibraries.Mallocng.Proofs.PlacedFetch2
import all VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase
import all VerifiedLibraries.Mallocng.Proofs.PlacedLeavesProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedLeavesRuntimeProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedLibcFreeHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedLibcFreeStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers1
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers2
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers3
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers4
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage1a
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2b
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocLargeHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocLargeProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocAbsorbHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocMremapAbsorb
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocMremapHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocNullPath
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocSizeToClass
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage1
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage3
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage3Absorb
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage3Entry
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage3Wf
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage4
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocWfHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocWfHelpers2
import all VerifiedLibraries.Mallocng.Proofs.SizeClasses
import all VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof
import all VerifiedLibraries.Mallocng.Proofs.TryAvailHelpers

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/- The executable proof rechecker below changes only the ambient placed-image
vocabulary. Every emitted declaration is checked by Lean's ordinary kernel. -/
def appendPortSvc (i : HeapAllocatorCarriedPlacement) : State → State := i.svc

theorem appendPortSvcValid (i : HeapAllocatorCarriedPlacement) :
    MallocngSvcValid (appendPortSvc i) := i.svcValid

end CaseStudies.AlloyRlp.Proofs

public meta section
namespace CaseStudies.AlloyRlp.Proofs.AppendRecheck
open Lean Meta

structure PortState where
  source : Environment
  needed : Std.HashMap Name Bool := {}
  done : Std.HashMap Name Name := {}

abbrev PortM := StateT PortState MetaM

def sourceInfo (n : Name) : PortM ConstantInfo := do
  match (← get).source.find? n with
  | some ci => return ci
  | none => throwError "missing source declaration {n}"

def targetName (n : Name) : Name := `CaseStudies.AlloyRlp.Proofs.AppendRechecked ++ n

def direct (n : Name) : Option Name :=
  let ns := `VerifiedLibraries.Mallocng.Proofs
  if n == ``VerifiedLibraries.mallocngLib then some ``heapAllocatorCarried
  else if n == ns ++ `MallocngMultiPlacement then some ``HeapAllocatorCarriedPlacement
  else if n == ns ++ `MallocngMultiPlacement.mk then some ``HeapAllocatorCarriedPlacement.mk
  else if n == ns ++ `MallocngMultiPlacement.rec then some ``HeapAllocatorCarriedPlacement.rec
  else if n == ns ++ `MallocngMultiPlacement.recOn then some ``HeapAllocatorCarriedPlacement.recOn
  else if n == ns ++ `MallocngMultiPlacement.casesOn then some ``HeapAllocatorCarriedPlacement.casesOn
  else if n == ns ++ `MallocngMultiPlacement.mpl then some ``HeapAllocatorCarriedPlacement.mpl
  else if n == ns ++ `MallocngMultiPlacement.placeable then some ``HeapAllocatorCarriedPlacement.placeable
  else if n == ns ++ `MallocngMultiPlacement.svc then some ``appendPortSvc
  else if n == ns ++ `MallocngMultiPlacement.svcValid then some ``appendPortSvcValid
  else none

partial def translate (names : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if let some t := direct n then some (.const t us)
      else if let some t := names[n]? then some (.const t us)
      else none
    | .proj n i v =>
      if let some t := direct n then some (.proj t i (translate names v))
      else if let some t := names[n]? then some (.proj t i (translate names v))
      else none
    | _ => none

partial def needed (n : Name) : PortM Bool := do
  if (direct n).isSome then return true
  if !(← getEnv).contains n then return true
  if let some yes := (← get).needed[n]? then return yes
  modify fun st => {st with needed := st.needed.insert n false}
  if !(n.toString.startsWith "VerifiedLibraries." || n.toString.startsWith "_private.VerifiedLibraries.") then return false
  let ci ← sourceInfo n
  let deps := match ci with
    | .thmInfo _ => ci.type.getUsedConstants
    | _ => ci.type.getUsedConstants ++ (ci.value?.getD (.sort .zero)).getUsedConstants
  for d in deps do
    if ← needed d then
      modify fun st => {st with needed := st.needed.insert n true}
      return true
  return false

partial def ensure (n : Name) : PortM Name := do
  if let some target := direct n then return target
  if let some target := (← get).done[n]? then return target
  let isNeeded ← needed n
  if !isNeeded then return n
  let ci ← sourceInfo n
  match ci with
  | .ctorInfo v =>
    let _ ← ensure v.induct
    return targetName n
  | .recInfo v =>
    let _ ← ensure (v.all.head!)
    return targetName n
  | .inductInfo v =>
    for ind in v.all do
      modify fun st => {st with done := st.done.insert ind (targetName ind)}
      let .inductInfo iv ← sourceInfo ind | throwError "expected inductive"
      for ctor in iv.ctors do
        modify fun st => {st with done := st.done.insert ctor (targetName ctor)}
    let mut types := []
    for ind in v.all do
      let .inductInfo iv ← sourceInfo ind | throwError "expected inductive"
      for d in iv.type.getUsedConstants do
        let _ ← ensure d
      let mut ctors := []
      for ctor in iv.ctors do
        let .ctorInfo cv ← sourceInfo ctor | throwError "expected constructor"
        for d in cv.type.getUsedConstants do
          let _ ← ensure d
        ctors := ctors ++ [{name := targetName ctor, type := translate (← get).done cv.type}]
      types := types ++ [{name := targetName ind, type := translate (← get).done iv.type, ctors}]
    addDecl (.inductDecl v.levelParams v.numParams types v.isUnsafe)
    return targetName n
  | _ => pure ()
  let target := targetName n
  modify fun st => {st with done := st.done.insert n target}
  let value := (ci.value? true).getD (.sort .zero)
  for d in ci.type.getUsedConstants ++ value.getUsedConstants do
    let _ ← ensure d
  let names := (← get).done
  match ci with
  | .thmInfo v => addDecl (.thmDecl { v with name := target, type := translate names v.type, value := translate names v.value })
  | .defnInfo v => addDecl (.defnDecl { v with name := target, type := translate names v.type, value := translate names v.value })
  | .opaqueInfo v => addDecl (.opaqueDecl { v with name := target, type := translate names v.type, value := translate names v.value })
  | _ => throwError "unsupported changed declaration {n}"
  return target

end CaseStudies.AlloyRlp.Proofs.AppendRecheck

open Lean Meta Elab Command in
run_cmd do
  let source ← liftIO <| importModules #[{module := `VerifiedLibraries.Mallocng.Proofs.Top}]
    (← getOptions) (trustLevel := 0) (leakEnv := true)
  liftTermElabM do
    let roots := [`VerifiedLibraries.Mallocng.Proofs.libcFree_stage1_ok,
      `VerifiedLibraries.Mallocng.Proofs.placed_nontrivialFree_ok,
      `VerifiedLibraries.Mallocng.Proofs.placed_libcFree_ok,
      `VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok,
      `VerifiedLibraries.Mallocng.Proofs.placed_allocSlot_full_ok,
      `VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tightK_uncond_ok,
      `VerifiedLibraries.Mallocng.Proofs.placed_libcRealloc_ok,
      `VerifiedLibraries.Mallocng.Proofs.reallocPlaced_entry_tight_ok]
    let (_, st) ← (do
      for root in roots do
        let target ← CaseStudies.AlloyRlp.Proofs.AppendRecheck.ensure root
        logInfo m!"Kernel rechecked root {target}").run {source}
    logInfo m!"Kernel rechecked {st.done.size} declarations"

end

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs

/-- Closed tight realloc certificate for the carried actual allocator image.
All internal allocator callees are supplied by their kernel-rechecked proofs. -/
theorem append_carried_realloc_tight (mpl : Arm64.Obj.MultiPlacement) (svc : Arm64.State → Arm64.State)
    (hPlace : heapAllocatorCarried.Placeable mpl)
    (hSvc : VerifiedLibraries.Mallocng.MallocngSvcValid svc) (γ : Arm64.GhostName) :
    AppendRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk mpl svc "realloc"
      (VerifiedLibraries.Mallocng.Proofs.mallocngReallocTightSpec
        VerifiedLibraries.Mallocng.Proofs.mallocngIface svc γ
        (VerifiedLibraries.Mallocng.mallocngAddrsOfPlacement mpl)) :=
  AppendRechecked.VerifiedLibraries.Mallocng.Proofs.reallocPlaced_entry_tight_ok
    (AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tightK_uncond_ok
      AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok
      (AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocSlot_full_ok
        AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok))
    (AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_libcFree_ok
      AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_nontrivialFree_ok)
    mpl svc hPlace hSvc γ

end CaseStudies.AlloyRlp.Proofs
