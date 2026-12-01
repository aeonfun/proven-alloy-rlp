module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeader
public import ProofLib.MallocngBridge
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def tchPurePC0 [RlpTierCHeapPlaced] : Program := tchPC0.withSvc noSyscalls

theorem tchPurePC0_fnOff_0x0 [RlpTierCHeapPlaced] :
    tchPurePC0.fnOff "alloy_rlp::decode::decode_append::<u64>" = 0 := rfl

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 203).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("tchPC0_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("tchPurePC0_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains oldName) then continue
    liftTermElabM do
      let ci ← getConstInfo oldName
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst oldName) xs]
        let val ← mkLambdaFVars xs prf
        let typ ← inferType val
        addDecl (.thmDecl { name := newName, levelParams := [], type := typ, value := val })
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``tchPC0 then some (.const ``tchPurePC0 us)
      else if n.getPrefix == ns && n.getString!.startsWith "tchPC0_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC0_" "tchPurePC0_")) us)
      else none
    | _ => none
  for suffix in ["empty", "literal", "shortString", "81_empty", "81", "emptyList"] do
    let source := ns ++ Name.mkSimple ("appendCore_" ++ suffix)
    let target := ns ++ Name.mkSimple ("appendCore_" ++ suffix ++ "_pure")
    let .thmInfo ci ← getConstInfo source | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

def appendCoreHeaderProcessSpec (bytes : List UInt8) (tag : Nat) : Spec AppendCoreMemory where
  pre := (appendCoreHeaderSpec bytes tag).pre
  post := fun m s0 sf =>
    ⌜ProofLib.NonSyscallPreserved s0 sf⌝ ∗ (appendCoreHeaderSpec bytes tag).post m s0 sf

/-- Lift the proved no-syscall header executions to the actual program and
record preservation of permissions and allocation/process accounting. -/
theorem appendCoreHeader_process_ok [RlpTierCHeapPlaced] (bytes : List UInt8) (tag : Nat)
    (hcore : subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderSpec bytes tag)) :
    subroutine_ok (tchPC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderProcessSpec bytes tag) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hcore x R s0 hpc hrun hpre hsp
    (hcl.of_base_code rfl rfl)
  rcases hout with ⟨hret, hcc, hpost⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · obtain ⟨hreal, hnsp⟩ := steps_lift_noSyscalls
      (prog := tchPC0.rebase tchPl0.base (fun _ => none))
      (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hs hret.2.2
    exact ⟨sf, hreal, Or.inl ⟨hret, hcc, Satisfies.mono (sepConj_mono_left
      (Entails.pure_right hnsp (Entails.refl _))) hpost⟩⟩
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

theorem appendCoreHeader_cross [RlpTierCHeapPlaced] (bytes : List UInt8) (tag : Nat)
    (hcore : subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderSpec bytes tag)) :
    subroutine_ok (tchPC11.rebase tchPl11.base (fun _ => none)) tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendCoreHeaderProcessSpec bytes tag)) := by
  have hr := appendCoreHeader_process_ok bytes tag hcore
  have hcl : subroutine_ok (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 0) tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendCoreHeaderProcessSpec bytes tag)) :=
    subroutine_ok_mono_entails hr (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

end CaseStudies.AlloyRlp.Proofs
