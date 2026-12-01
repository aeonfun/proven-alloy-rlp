module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def tchPurePC11 [RlpTierCHeapPlaced] : Program := tchPC11.withSvc noSyscalls

gen_placed_fnOffs tchPurePC11 tchLib11 appendExportCharSyms
  appendExportSyms_eq appendExportSyms_fresh

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 63).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("tchPC11_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("tchPurePC11_rebase_fetch_" ++ suffix)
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
    elabCommand (← `(attribute [simp, arm64_norm, wp_norm] $(mkIdent newName):ident))

/-- Transport the proved pure core to the wrapper while keeping the same
no-syscall supervisor. This supports a subsequent whole-execution permission
lift, including every stack store before and after the core call. -/
theorem appendCoreHeader_pure_cross [RlpTierCHeapPlaced] (bytes : List UInt8) (tag : Nat)
    (hcore : subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base
      (appendCoreHeaderSpec bytes tag)) :
    subroutine_ok (tchPurePC11.rebase tchPl11.base (fun _ => none)) tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendCoreHeaderSpec bytes tag)) := by
  have hcl : subroutine_ok
      (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 0 (fun _ => none) (fun _ => none) noSyscalls)
      tchPl0.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendCoreHeaderSpec bytes tag)) := by
    change subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl0.base _
    exact subroutine_ok_mono_entails hcore (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block_hooks (by decide) hcl
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = (tchPC11.rebase tchPl11.base (fun _ => none)).externAt? pc
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm) rfl

/-- The wrapper's actual relaxable ADRP/ADD pair at the no-syscall supervisor.
The generic upstream pair rule is independent of the supervisor, so both
linker relaxation choices remain proved over the real retained bytes. -/
theorem tchPurePC11_pairStep_0x40 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) (hb : b = tchPl11.base)
    {tgt : BitVec 64} {s : State} {P : SepProp} {post : State → SepProp → Prop}
    {oom : State → SepProp}
    (hpc : s.pc = b + 64#64) (hrun : s.status = .Running)
    (hnext : SepWP (tchPurePC11.rebase b X) tgt
      ((s.writeReg64 (.gpr 10#5) (tchMpl.ρ appendErrorTableSym)).setPC (b + 72#64))
      P post oom) :
    SepWP (tchPurePC11.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry := { off := 64, kind := .adrpHi21, sym := appendErrorTableSym }
  have hrel : alloyRlpTierCHeapMultiLib.blocks[11].relaxableAt 64 = true := by decide
  have hr : alloyRlpTierCHeapMultiLib.blocks[11].relocAt? 64 = some r := by decide
  have hrd : (alloyRlpTierCHeapMultiLib.blocks[11].wordAt 64).extractLsb' 0 5 = 10#5 := by decide
  have hl : lookupBlockSym appendErrorTableSym alloyRlpTierCHeapMultiLib.blocks = none := by decide
  have ht := MultiPlacedLib.sepWP_relaxablePair (lib := alloyRlpTierCHeapMultiLib)
    (mpl := tchMpl) (i := 11) (svc := noSyscalls)
    (tgt := tgt) (P := P) (post := post) (oom := oom) (X := X) (by decide)
    RlpTierCHeapPlaced.placeable hrel hr hrd (by decide) hpc hrun
  have hprog : alloyRlpTierCHeapMultiLib.blockProgram tchMpl 11
      X (fun _ => none) noSyscalls =
      tchPurePC11.rebase tchPl11.base X := by rfl
  have hbase : tchMpl.base 11 = tchPl11.base := rfl
  apply ht
  simpa [r, MultiPlacedLib.resolve, hl, addSignedAddr, hprog, hbase] using hnext

end CaseStudies.AlloyRlp.Proofs
