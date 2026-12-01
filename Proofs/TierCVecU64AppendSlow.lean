module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapU64SlowProcess
import all CaseStudies.AlloyRlp.Proofs.HeapU64SlowProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

abbrev appendSlowMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches appendSlow 2 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 142 rebase rho sub [0 → 564]

def appendSlowCharSyms := sym_chars_of% appendSlowProg2
theorem appendSlowSyms_eq : appendSlowLib2.text.symbols = toStringSymbols appendSlowCharSyms := rfl
theorem appendSlowSyms_fresh : allFreshCharSymbols appendSlowCharSyms = true := by decide
gen_placed_fnOffs appendSlowPC2 appendSlowLib2 appendSlowCharSyms appendSlowSyms_eq appendSlowSyms_fresh

theorem appendSlow_u64_code : appendSlowLib2.text.code = heapLib1.text.code := by decide
theorem appendSlow_u64_relocs : appendSlowLib2.text.relocs =
    [{ off := 80, kind := .call26, sym := "memcpy" }] := by decide

def appendSlowSvcPC2 (svc : State → State) [RlpTierCHeapPlaced] : Program := appendSlowPC2.withSvc svc

/- Reinstantiate the checked actual scalar fallback paths at the distinct
Tier C placement, with arbitrary syscall service. The real fallback guard
excludes memcpy; all instructions and all header/error widths are rechecked. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let svcTy ← liftTermElabM (mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State))
  for suffix in #["base"] ++ (List.range 142).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("appendSlowPC2_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("appendSlowSvcPC2_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      withLocalDeclD `svc svcTy fun svc => do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[lhs.getArg! 0, svc, lhs.getArg! 1]
          let value ← mkLambdaFVars (#[svc] ++ xs)
            (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
          addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })
  let translate := fun (svc : Expr) (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``RlpHeapPlaced then some (.const ``RlpTierCHeapPlaced us)
      else if n == ``RlpHeapPlaced.mpl then some (.const ``RlpTierCHeapPlaced.mpl us)
      else if n == ``RlpHeapPlaced.placeable then some (.const ``RlpTierCHeapPlaced.placeable us)
      else if n == ``heapMpl then some (.const ``nestedMpl us)
      else if n == ``heapPC1 then some (mkApp (.const ``appendSlowSvcPC2 us) svc)
      else if n == ``heapPl1 then some (.const ``appendSlowPl2 us)
      else if n == ``heapLib1 then some (.const ``appendSlowLib2 us)
      else if n == ``heapProg1 then some (.const ``appendSlowProg2 us)
      else if n == ``heapTree1 then some (.const ``appendSlowTree2 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some svc
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC1_" then
        some (mkApp (.const (ns ++ Name.mkSimple
          (n.getString!.replace "heapPC1_" "appendSlowSvcPC2_")) us) svc)
      else none
    | _ => none
  let ci ← getConstInfo ``appendSlowPC2_fnOff_0x0
  let prf ← match ci with
    | .opaqueInfo val => pure val.value
    | .thmInfo val => pure val.value
    | .defnInfo val => pure val.value
    | _ => throwError "expected checked function offset"
  liftTermElabM do
    withLocalDeclD `svc svcTy fun svc => do
      let tr := fun (e : Expr) => e.replace fun
        | .const n us => if n == ``appendSlowPC2 then some (mkApp (.const ``appendSlowSvcPC2 us) svc) else none
        | _ => none
      let tp ← mkForallFVars #[svc] (tr ci.type)
      let val ← mkLambdaFVars #[svc] (tr prf)
      addDecl (.thmDecl {
        name := ns ++ Name.mkSimple "appendSlowSvcPC2_fnOff_0x0"
        levelParams := ci.levelParams
        type := tp
        value := val })
  for suffix in ["empty", "cons"] do
    let source := ns ++ Name.mkSimple ("heapU64Process_" ++ suffix)
    let target := ns ++ Name.mkSimple ("appendU64SlowProcess_" ++ suffix)
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      withLocalDeclD `svc svcTy fun svc => do
        let tp ← mkForallFVars #[svc] (translate svc ci.type)
        let val ← mkLambdaFVars #[svc] (translate svc ci.value)
        addDecl (.thmDecl {
          name := target
          levelParams := ci.levelParams
          type := tp
          value := val })

theorem appendU64Slow_svc_ok [RlpTierCHeapPlaced] (svc : State → State) (bytes : List UInt8) :
    subroutine_ok ((appendSlowSvcPC2 svc).rebase appendSlowPl2.base (fun _ => none)) appendSlowPl2.base
      (heapU64FallbackSpec bytes) := by
  have ht : let prog := (appendSlowSvcPC2 svc).rebase appendSlowPl2.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<8>")
        (heapU64FallbackSpec bytes) := by
    cases bytes with
    | nil => exact appendU64SlowProcess_empty svc
    | cons first tail => exact appendU64SlowProcess_cons svc first tail
  simpa only [Program.fnAddr_rebase, appendSlowSvcPC2_fnOff_0x0, BitVec.add_zero] using ht

/-- Transport only the actual checked fallback instruction execution to its
caller, with identical syscall service and no external hooks. -/
theorem appendU64Slow_cross [RlpTierCHeapPlaced] (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (bytes : List UInt8) :
    subroutine_ok P appendSlowPl2.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl (heapU64FallbackSpec bytes)) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hpre' : s0.mem ⊨ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem⌝ ∗
      ((heapU64FallbackSpec bytes).pre x s0 ∗ R) := by
    simpa [MultiPlacedLib.withCodeLoaded, sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hpre'
  have hcl : ((appendSlowSvcPC2 P.svc).rebase appendSlowPl2.base (fun _ => none)).CodeLoaded s0.mem :=
    (hpre'.1 2 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (appendU64Slow_svc_ok P.svc bytes) x R s0 hpc hrun hpre'.2 hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P)
    (Q := (appendSlowSvcPC2 P.svc).rebase appendSlowPl2.base (fun _ => none))
    (by intro pc; rw [hext]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    rfl hs, hout⟩

end CaseStudies.AlloyRlp.Proofs
