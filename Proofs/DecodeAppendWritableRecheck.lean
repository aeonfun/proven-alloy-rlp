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

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritablePlacement
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableHuge

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

public meta section
namespace CaseStudies.AlloyRlp.Proofs.AppendWritableRecheck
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

def targetName (n : Name) : Name := `CaseStudies.AlloyRlp.Proofs.AppendWritableRechecked ++ n

def direct (n : Name) : Option Name :=
  let ns := `VerifiedLibraries.Mallocng.Proofs
  if n == ``VerifiedLibraries.mallocngLib then some ``heapAllocatorCarried
  else if n == ns ++ `MallocngMultiPlacement then some ``AppendWritablePlacement
  else if n == ns ++ `MallocngMultiPlacement.mk then some ``AppendWritablePlacement.mk
  else if n == ns ++ `MallocngMultiPlacement.rec then some ``AppendWritablePlacement.rec
  else if n == ns ++ `MallocngMultiPlacement.recOn then some ``AppendWritablePlacement.recOn
  else if n == ns ++ `MallocngMultiPlacement.casesOn then some ``AppendWritablePlacement.casesOn
  else if n == ns ++ `MallocngMultiPlacement.mpl then some ``AppendWritablePlacement.mpl
  else if n == ns ++ `MallocngMultiPlacement.placeable then some ``AppendWritablePlacement.placeable
  else if n == ns ++ `MallocngMultiPlacement.svc then some ``appendWritablePortSvc
  else if n == ns ++ `MallocngMultiPlacement.svcValid then some ``appendWritablePortSvcValid
  else if n == ``VerifiedLibraries.Mallocng.MallocngSvcValid then some ``AppendWritableSvcValid
  else if n.toString.endsWith ".evalInst_svc0_execBrk" then some ``appendWritable_brk_eval
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_munmap_rawLen then some ``AppendWritableWrappers.step_svc_munmap_rawLen
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_mprotect_rw then some ``AppendWritableWrappers.step_svc_mprotect_rw
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_mmap_fixed_protNone then some ``AppendWritableWrappers.step_svc_mmap_fixed_protNone
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_mmap_rw_rawLen then some ``AppendWritableWrappers.step_svc_mmap_rw_rawLen
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_mmap_protNone_rawLen then some ``AppendWritableWrappers.step_svc_mmap_protNone_rawLen
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_mremap_tight then some ``AppendWritableWrappers.step_svc_mremap_tight
  else if n == ``VerifiedLibraries.Mallocng.Proofs.step_svc_mremap then some ``AppendWritableWrappers.step_svc_mremap
  else if n == ``VerifiedLibraries.Mallocng.Proofs.SepWP.step_svc_oom_huge_mmap then some ``AppendWritableWrappers.SepWP.step_svc_oom_huge_mmap
  else if n == ``VerifiedLibraries.Mallocng.Proofs.SepWP.step_svc_oom_huge_mmap_placed then some ``AppendWritableWrappers.SepWP.step_svc_oom_huge_mmap_placed
  else none

partial def translatePure (names : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      if let some t := direct n then some (.const t us)
      else if let some t := names[n]? then some (.const t us)
      else none
    | .proj n i v =>
      if let some t := direct n then some (.proj t i (translatePure names v))
      else if let some t := names[n]? then some (.proj t i (translatePure names v))
      else none
    | _ => none

/-- Rebuild under genuine local binders so added brk monotonicity arguments
are derived from the actual machine-path equalities. Every result is kernel checked. -/
partial def translate (names : Std.HashMap Name Name) (e : Expr) : MetaM Expr := do
  let hasBrk := (e.find? fun x => match x with
    | .const n _ => n.toString.endsWith ".evalInst_svc0_execBrk"
    | _ => false).isSome
  if !hasBrk then return translatePure names e
  match e with
  | .const n us =>
    if let some t := direct n then return .const t us
    else if let some t := names[n]? then return .const t us
    else return e
  | .forallE n ty body bi =>
    let ty' ← translate names ty
    withLocalDecl n bi ty' fun x => do
      let body' ← translate names (body.instantiate1 x)
      mkForallFVars #[x] body'
  | .lam n ty body bi =>
    let ty' ← translate names ty
    withLocalDecl n bi ty' fun x => do
      let body' ← translate names (body.instantiate1 x)
      mkLambdaFVars #[x] body'
  | .letE n ty val body _ =>
    let ty' ← translate names ty
    let val' ← translate names val
    withLetDecl n ty' val' fun x => do
      let body' ← translate names (body.instantiate1 x)
      mkLetFVars #[x] body'
  | .app _ _ =>
    let f := e.getAppFn
    let args ← e.getAppArgs.mapM (translate names)
    let f' ← translate names f
    let out := mkAppN f' args
    if let .const n _ := f then
      if n.toString.endsWith ".evalInst_svc0_execBrk" && args.size == 3 then
        let .forallE _ ty _ _ ← whnf (← inferType out) | throwError "brk guard is missing"
        let parts := ty.getAppArgs
        let mut proof : Option Expr := none
        for hyp in ← getLocalHyps do
          if ← isDefEq (← inferType hyp) parts[0]! then
            proof := some (← mkAppOptM ``Or.inl #[some parts[0]!, some parts[1]!, some hyp])
            break
        let prf ← match proof with
          | some p => pure p
          | none => do
            let goal ← mkFreshExprMVar parts[1]!
            let some g ← goal.mvarId!.falseOrByContra | throwError "brk guard closed unexpectedly"
            g.withContext do
              let hyps := (← getLocalHyps).toList
              let mut facts := hyps
              for hyp in hyps do
                let ht ← inferType hyp
                if ht.isAppOfArity ``Eq 3 then
                  let args := ht.getAppArgs
                  let alpha := args[0]!
                  if alpha.isAppOfArity ``BitVec 1 then
                    let toNat := mkApp (mkConst ``BitVec.toNat) alpha.getAppArgs[0]!
                    facts := facts ++ [← mkAppM ``congrArg #[toNat, hyp]]
              for d in ← getLCtx do
                if let some val := d.value? then
                  if d.type.isAppOfArity ``BitVec 1 then
                    let fn := mkApp (mkConst ``BitVec.toNat) d.type.getAppArgs[0]!
                    let lhs := mkApp fn d.toExpr
                    let rhs := mkApp fn val
                    let et ← mkEq lhs rhs
                    facts := facts ++ [mkApp2 (mkConst ``id [Level.zero]) et (← mkEqRefl lhs)]
              Lean.Elab.Tactic.Omega.omega facts g
            mkAppOptM ``Or.inr #[some parts[0]!, some parts[1]!, some (← instantiateMVars goal)]
        return mkApp out prf
    return out
  | .proj n i v =>
    let v' ← translate names v
    return .proj ((direct n).getD (names[n]?.getD n)) i v'
  | .mdata d v => return .mdata d (← translate names v)
  | _ => return e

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
        ctors := ctors ++ [{name := targetName ctor, type := ← translate (← get).done cv.type}]
      types := types ++ [{name := targetName ind, type := ← translate (← get).done iv.type, ctors}]
    addDecl (.inductDecl v.levelParams v.numParams types v.isUnsafe)
    return targetName n
  | _ => pure ()
  let target := targetName n
  modify fun st => {st with done := st.done.insert n target}
  let value := (ci.value? true).getD (.sort .zero)
  for d in ci.type.getUsedConstants ++ value.getUsedConstants do
    let _ ← ensure d
  let names := (← get).done
  try
   match ci with
   | .thmInfo v => addDecl (.thmDecl { v with name := target, type := ← translate names v.type, value := ← translate names v.value })
   | .defnInfo v => addDecl (.defnDecl { v with name := target, type := ← translate names v.type, value := ← translate names v.value })
   | .opaqueInfo v => addDecl (.opaqueDecl { v with name := target, type := ← translate names v.type, value := ← translate names v.value })
   | _ => throwError "unsupported changed declaration {n}"
  catch ex => throwError "kernel recheck failed for {n}: {ex.toMessageData}"
  return target

end CaseStudies.AlloyRlp.Proofs.AppendWritableRecheck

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
        let target ← CaseStudies.AlloyRlp.Proofs.AppendWritableRecheck.ensure root
        logInfo m!"Kernel rechecked root {target}").run {source}
    logInfo m!"Kernel rechecked {st.done.size} declarations"

end
