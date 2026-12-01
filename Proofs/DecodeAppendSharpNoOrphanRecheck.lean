module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpNoOrphanFinish
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

public meta section
namespace CaseStudies.AlloyRlp.Proofs.AppendSharpNoOrphanRecheck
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

def targetName (n : Name) : Name := `CaseStudies.AlloyRlp.Proofs.AppendSharpNoOrphanRechecked ++ n

def direct (n : Name) : Option Name :=
  if n == ``CaseStudies.AlloyRlp.Proofs.AppendLoopOom then some ``AppendSharpNoOrphanChildOom
  else if n == ``CaseStudies.AlloyRlp.Proofs.AppendGrowthOom then some ``AppendSharpNoOrphanGrowthOom
  else if n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix_steps then some ``appendSharpNoOrphanGrowthOom_prefix_steps
  else if n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix then some ``appendSharpNoOrphanGrowthOom_prefix
  else if n == ``CaseStudies.AlloyRlp.Proofs.append_grow_malloc then some ``appendSharpNoOrphan_grow_malloc
  else if n == ``CaseStudies.AlloyRlp.Proofs.append_finish_realloc then some ``appendSharpNoOrphan_finish_realloc
  else if n == ``Arm64.Syscall.standard then some ``ProofLib.allocMallocng
  else if n == ``ProofLib.steps_lift_noSyscalls then some ``append_steps_lift_noSyscalls
  else if n == ``Arm64.svcKeepsFrozen_standard then some ``append_allocSvc_keepsFrozen
  else if n == ``CaseStudies.AlloyRlp.AllocatorContract then some ``appendProvedAllocator
  else if n == ``appendAllocator_malloc_ok then some ``appendRestricted_malloc_ok
  else if n == ``appendAllocator_realloc_ok then some ``appendRestricted_realloc_ok
  else none

structure Scope where
  budget : Option Expr := none
  ivs : Option Expr := none
  vmFacts : List (Expr × Expr × Expr) := []

def underBinder (s : Scope) (n : Name) (ty : Expr) : Scope := Id.run do
  let lift := fun e : Expr => e.liftLooseBVars 0 1
  let mut out : Scope := {
    budget := s.budget.map lift
    ivs := s.ivs.map lift
    vmFacts := s.vmFacts.map fun (a,b,h) => (lift a, lift b, lift h) }
  if ty.isConstOf ``VerifiedLibraries.Mallocng.MallocngBudget then
    out := {out with budget := some (.bvar 0)}
  if n.toString == "ivs" then out := {out with ivs := some (.bvar 0)}
  if ty.getAppFn.isConstOf ``ProofLib.NonSyscallPreserved then
    let args := ty.getAppArgs
    if args.size == 2 then
      out := {out with vmFacts := (lift args[0]!, lift args[1]!, .bvar 0) :: out.vmFacts}
  return out

/-- Source scopes retain the exact current budget and intervals. At each
nonallocating prefix use the already proved NonSyscallPreserved certificate;
no new trace or permission assumption is generated. Kernel checking validates
every inserted proof argument and the complete resulting declaration. -/
partial def translate (names : Std.HashMap Name Name) (e : Expr)
    (scope : Scope := {}) : Expr :=
  e.replace fun
    | .forallE n ty body bi =>
      some (.forallE n (translate names ty scope)
        (translate names body (underBinder scope n ty)) bi)
    | .lam n ty body bi =>
      some (.lam n (translate names ty scope)
        (translate names body (underBinder scope n ty)) bi)
    | .letE n ty val body nondep =>
      some (.letE n (translate names ty scope) (translate names val scope)
        (translate names body (underBinder scope n ty)) nondep)
    | app@(.app _ _) =>
      let args := app.getAppArgs
      match app.getAppFn, scope.budget, scope.ivs with
      | .const n us, some budget, some ivs =>
        if n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix && args.size == 11 then
          if let some (_,_,hv) := scope.vmFacts.find? (fun (a,b,_) => a == args[4]! && b == args[5]!) then
            let fn := mkAppN (.const ``appendSharpNoOrphanGrowthOom_prefix us) #[budget, ivs]
            let args' := (args.extract 0 10) ++ #[hv] ++ (args.extract 10 11)
            some (mkAppN fn (args'.map (fun a => translate names a scope)))
          else none
        else none
      | _, _, _ => none
    | .const n us =>
      if n == ``CaseStudies.AlloyRlp.Proofs.AppendLoopOom ||
          n == ``CaseStudies.AlloyRlp.Proofs.AppendGrowthOom ||
          n == ``CaseStudies.AlloyRlp.Proofs.appendGrowthOom_prefix then
        match scope.budget, scope.ivs, direct n with
        | some budget, some ivs, some t => some (mkAppN (.const t us) #[budget,ivs])
        | _, _, _ => none
      else if let some t := direct n then some (.const t us)
      else if let some t := names[n]? then some (.const t us)
      else none
    | .proj n i v =>
      if let some t := direct n then some (.proj t i (translate names v scope))
      else if let some t := names[n]? then some (.proj t i (translate names v scope))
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

end CaseStudies.AlloyRlp.Proofs.AppendSharpNoOrphanRecheck

open Lean Meta Elab Command in
run_cmd do
  let source ← liftIO <| importModules
    #[{module := `CaseStudies.AlloyRlp.Proofs.DecodeAppendExecution, importAll := true}]
    (← getOptions) (trustLevel := 0) (leakEnv := true)
  liftTermElabM <| withoutExporting do
    let (_, st) ← (do
      for root in [`CaseStudies.AlloyRlp.Proofs.appendCore_child_step,
          `CaseStudies.AlloyRlp.Proofs.appendCore_growing_error] do
        let target ← CaseStudies.AlloyRlp.Proofs.AppendSharpNoOrphanRecheck.ensure root
        logInfo m!"Kernel rechecked budget-OOM child root {target}").run {source}
    logInfo m!"Kernel rechecked {st.done.size} restricted declarations"
