module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpBudgetFinish
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

public meta section
namespace CaseStudies.AlloyRlp.Proofs.AppendSharpBudgetRecheck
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

def targetName (n : Name) : Name := `CaseStudies.AlloyRlp.Proofs.AppendSharpBudgetRechecked ++ n

def direct (n : Name) : Option Name :=
  if n == ``CaseStudies.AlloyRlp.Proofs.AppendLoopOom then some ``AppendSharpBudgetChildOom
  else if n == ``CaseStudies.AlloyRlp.Proofs.AppendGrowthOom then some ``AppendSharpBudgetGrowthOom
  else if n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix_steps then some ``appendSharpBudgetGrowthOom_prefix_steps
  else if n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix then some ``appendSharpBudgetGrowthOom_prefix
  else if n == ``CaseStudies.AlloyRlp.Proofs.append_grow_malloc then some ``appendSharpBudget_grow_malloc
  else if n == ``CaseStudies.AlloyRlp.Proofs.append_finish_realloc then some ``appendSharpBudget_finish_realloc
  else if n == ``Arm64.Syscall.standard then some ``ProofLib.allocMallocng
  else if n == ``ProofLib.steps_lift_noSyscalls then some ``append_steps_lift_noSyscalls
  else if n == ``Arm64.svcKeepsFrozen_standard then some ``append_allocSvc_keepsFrozen
  else if n == ``CaseStudies.AlloyRlp.AllocatorContract then some ``appendProvedAllocator
  else if n == ``appendAllocator_malloc_ok then some ``appendRestricted_malloc_ok
  else if n == ``appendAllocator_realloc_ok then some ``appendRestricted_realloc_ok
  else none

/-- Keep the full source ghost budget in scope while translating a proof.
The original peak-count argument remains present, so congruence and partial
applications retain their original function types. Every result is rechecked
by the ordinary Lean kernel. -/
partial def translate (names : Std.HashMap Name Name) (e : Expr)
    (budget : Option Expr := none) : Expr :=
  let under (ty : Expr) : Option Expr :=
    if ty.isConstOf ``VerifiedLibraries.Mallocng.MallocngBudget then some (.bvar 0)
    else budget.map (fun b => b.liftLooseBVars 0 1)
  e.replace fun
    | .forallE n ty body bi =>
      some (.forallE n (translate names ty budget) (translate names body (under ty)) bi)
    | .lam n ty body bi =>
      some (.lam n (translate names ty budget) (translate names body (under ty)) bi)
    | .letE n ty val body nondep =>
      some (.letE n (translate names ty budget) (translate names val budget)
        (translate names body (under ty)) nondep)
    | .const n us =>
      if n == ``CaseStudies.AlloyRlp.Proofs.AppendLoopOom ||
          n == ``CaseStudies.AlloyRlp.Proofs.AppendGrowthOom ||
          n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix then
        if let some b := budget then
          if let some t := direct n then some (.app (.const t us) b) else none
        else none
      else if let some t := direct n then some (.const t us)
      else if let some t := names[n]? then some (.const t us)
      else none
    | .proj n i v =>
      if let some t := direct n then some (.proj t i (translate names v budget))
      else if let some t := names[n]? then some (.proj t i (translate names v budget))
      else none
    | _ => none

partial def needed (n : Name) : PortM Bool := do
  if (direct n).isSome then return true
  let ns := n.toString
  if !(ns.startsWith "CaseStudies." || ns.startsWith "ProofLib." ||
      ns.startsWith "Arm64." || ns.startsWith "_private.CaseStudies." ||
      ns.startsWith "_private.ProofLib.") then return false
  if !(← getEnv).contains n then return true
  if let some yes := (← get).needed[n]? then return yes
  modify fun st => {st with needed := st.needed.insert n false}
  let ci ← sourceInfo n
  if n.toString.startsWith "Arm64." || n.toString.startsWith "_private.ProofLib.Invariant." then
    match ci with
    | .thmInfo _ => pure ()
    | _ => return false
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
  try
    match ci with
    | .thmInfo v => addDecl (.thmDecl { v with name := target, type := translate names v.type, value := translate names v.value })
    | .defnInfo v => addDecl (.defnDecl { v with name := target, type := translate names v.type, value := translate names v.value })
    | .opaqueInfo v => addDecl (.opaqueDecl { v with name := target, type := translate names v.type, value := translate names v.value })
    | _ => throwError "unsupported changed declaration {n}"
  catch ex =>
    throwError "kernel recheck failed for {n}: {ex.toMessageData}"
  return target

end CaseStudies.AlloyRlp.Proofs.AppendSharpBudgetRecheck

open Lean Meta Elab Command in
run_cmd do
  let source ← liftIO <| importModules
    #[{module := `CaseStudies.AlloyRlp.Proofs.DecodeAppendExecution, importAll := true}]
    (← getOptions) (trustLevel := 0) (leakEnv := true)
  liftTermElabM <| withoutExporting do
    let (_, st) ← (do
      for root in [`CaseStudies.AlloyRlp.Proofs.appendCore_child_step,
          `CaseStudies.AlloyRlp.Proofs.appendCore_growing_error] do
        let target ← CaseStudies.AlloyRlp.Proofs.AppendSharpBudgetRecheck.ensure root
        logInfo m!"Kernel rechecked budget-OOM child root {target}").run {source}
    logInfo m!"Kernel rechecked {st.done.size} restricted declarations"
