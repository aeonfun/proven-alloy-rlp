module

public import CaseStudies.AlloyRlp.Proofs.HeapU64SlowProcess
import all CaseStudies.AlloyRlp.Proofs.HeapU64SlowProcess
import all CaseStudies.AlloyRlp.Proofs.HeapU64Slow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

def heapPurePC1 [RlpHeapPlaced] : Program := heapPC1.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 142).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("heapPC1_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapPurePC1_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let value ← mkLambdaFVars xs (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := [], type, value })

gen_placed_fnOffs heapPurePC1 heapLib1 heapU64SlowCharSyms heapU64SlowSyms_eq heapU64SlowSyms_fresh

/- Recheck the existing fallback instruction proof at the no-syscall service.
The source proof excludes the memcpy path by the real caller's fallback guard;
no code bytes, hooks or allocator behavior are changed. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC1 then some (.const ``heapPurePC1 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC1_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "heapPC1_" "heapPurePC1_")) us)
      else none
    | _ => none
  for suffix in ["empty", "cons"] do
    let source := ns ++ Name.mkSimple ("heapU64Process_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapU64PureProcess_" ++ suffix)
    let .thmInfo ci ← getConstInfo source | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem heapU64Slow_pure_process_ok [RlpHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (heapPurePC1.rebase heapPl1.base (fun _ => none)) heapPl1.base
      (heapU64FallbackSpec bytes) := by
  have ht : let prog := heapPurePC1.rebase heapPl1.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<8>")
        (heapU64FallbackSpec bytes) := by
    cases bytes with
    | nil => exact heapU64PureProcess_empty
    | cons first tail => exact heapU64PureProcess_cons first tail
  simpa only [Program.fnAddr_rebase, heapPurePC1_fnOff_0x0, BitVec.add_zero] using ht

/-- Service-parametric program used only to transport the checked non-syscall
fallback paths into their real caller. -/
def heapSvcPC1 (svc : State → State) [RlpHeapPlaced] : Program := heapPC1.withSvc svc

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let svcTy ← liftTermElabM (mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State))
  for suffix in #["base"] ++ (List.range 142).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("heapPC1_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapSvcPC1_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      withLocalDeclD `svc svcTy fun svc => do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc
            #[lhs.getArg! 0, svc, lhs.getArg! 1]
          let value ← mkLambdaFVars (#[svc] ++ xs)
            (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
          let type ← inferType value
          addDecl (.thmDecl { name := target, levelParams := [], type, value })
  let translatePC := fun (svc : Expr) (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC1 then some (mkApp (.const ``heapSvcPC1 us) svc)
      else if n == ``Syscall.standard || n == ``execSyscall then some svc
      else none
    | _ => none
  for source in [``heapPC1_fnOff_0x0] do
    let ci ← getConstInfo source
    let prf ← match ci with
      | .opaqueInfo val => pure val.value
      | .thmInfo val => pure val.value
      | .defnInfo val => pure val.value
      | _ => throwError "expected an offset proof, got {ci.name}"
    let target := ns ++ `heapSvcPC1_fnOff_0x0
    liftTermElabM do
      withLocalDeclD `svc svcTy fun svc => do
        let type ← mkForallFVars #[svc] (translatePC svc ci.type)
        let value ← mkLambdaFVars #[svc] (translatePC svc prf)
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })
  for suffix in ["empty", "cons"] do
    let source := ns ++ Name.mkSimple ("heapU64Process_" ++ suffix)
    let target := ns ++ Name.mkSimple ("heapU64SvcProcess_" ++ suffix)
    let .thmInfo ci ← getConstInfo source | throwError "expected a proved theorem"
    liftTermElabM do
      withLocalDeclD `svc svcTy fun svc => do
        let translate := fun (e : Expr) => (translatePC svc e).replace fun
          | .const n us =>
            if n.getPrefix == ns && n.getString!.startsWith "heapPC1_" then
              some (mkApp (.const (ns ++ Name.mkSimple
                (n.getString!.replace "heapPC1_" "heapSvcPC1_")) us) svc)
            else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate ci.value)
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })

theorem heapU64Slow_svc_process_ok [RlpHeapPlaced] (svc : State → State) (bytes : List UInt8) :
    subroutine_ok ((heapSvcPC1 svc).rebase heapPl1.base (fun _ => none)) heapPl1.base
      (heapU64FallbackSpec bytes) := by
  have ht : let prog := (heapSvcPC1 svc).rebase heapPl1.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<8>")
        (heapU64FallbackSpec bytes) := by
    cases bytes with
    | nil => exact heapU64SvcProcess_empty svc
    | cons first tail => exact heapU64SvcProcess_cons svc first tail
  simpa only [Program.fnAddr_rebase, heapSvcPC1_fnOff_0x0, BitVec.add_zero] using ht

theorem heapU64Slow_cross [RlpHeapPlaced] (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (bytes : List UInt8) :
    subroutine_ok P heapPl1.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapU64FallbackSpec bytes)) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hpre' : s0.mem ⊨ ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝ ∗
      ((heapU64FallbackSpec bytes).pre x s0 ∗ R) := by
    simpa [MultiPlacedLib.withCodeLoaded, sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hpre'
  have hcl : ((heapSvcPC1 P.svc).rebase heapPl1.base (fun _ => none)).CodeLoaded s0.mem :=
    (hpre'.1 1 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (heapU64Slow_svc_process_ok P.svc bytes) x R s0 hpc hrun hpre'.2 hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P)
    (Q := (heapSvcPC1 P.svc).rebase heapPl1.base (fun _ => none))
    (by intro pc; rw [hext]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    rfl hs, hout⟩

end CaseStudies.AlloyRlp.Proofs
