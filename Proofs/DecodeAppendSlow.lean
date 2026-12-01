module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced
public import CaseStudies.AlloyRlp.Proofs.U64Slow
public import ProofLib.MallocngBridge
public import ProofLib.Process.OracleEq
import all CaseStudies.AlloyRlp.Proofs.U64Slow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tch 2 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 142 rebase rho sub [0 → 564]

def appendU64SlowCharSyms := sym_chars_of% tchProg2
theorem appendU64SlowSyms_eq : tchLib2.text.symbols = toStringSymbols appendU64SlowCharSyms := rfl
theorem appendU64SlowSyms_fresh : allFreshCharSymbols appendU64SlowCharSyms = true := by decide
gen_placed_fnOffs tchPC2 tchLib2 appendU64SlowCharSyms appendU64SlowSyms_eq appendU64SlowSyms_fresh

theorem append_u64Slow_code : tchLib2.text.code = rlpLib7.text.code := by decide

@[simp, arm64_norm, wp_norm] theorem appendU64Slow_address [RlpTierCHeapPlaced] (i : Nat) :
    (alloyRlpTierCHeapMultiLib.blockPlacement tchMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<8>" = tchPl2.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<8>"
      alloyRlpTierCHeapMultiLib.blocks = some (2, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, tchPl2]

def tchPurePC2 [RlpTierCHeapPlaced] : Program := tchPC2.withSvc noSyscalls

theorem tchPurePC2_fnOff_0x0 [RlpTierCHeapPlaced] :
    tchPurePC2.fnOff "alloy_rlp::decode::decode_integer_slow::<8>" = 0 := rfl

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 142).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let oldName := ns ++ Name.mkSimple ("tchPC2_rebase_fetch_" ++ suffix)
    let newName := ns ++ Name.mkSimple ("tchPurePC2_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains oldName) then continue
    liftTermElabM do
      let ci ← getConstInfo oldName
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let prog := lhs.getArg! 0
        let pc := lhs.getArg! 1
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[prog, mkConst ``noSyscalls, pc]
        let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst oldName) xs]
        let val ← mkLambdaFVars xs prf
        let typ ← inferType val
        addDecl (.thmDecl { name := newName, levelParams := [], type := typ, value := val })

/- Reinstantiate the existing instruction-level proof at the heap view's fetch
lemmas. This generates ordinary theorem declarations, checked by Lean's kernel;
it neither assumes a Tier A placement nor adds a runtime hook. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let replacements : List (Name × Name) :=
    [(`CaseStudies.AlloyRlp.Proofs.RlpPlaced, ``RlpTierCHeapPlaced),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.mpl, ``RlpTierCHeapPlaced.mpl),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.placeable, ``RlpTierCHeapPlaced.placeable)] ++
    (["PC", "Pl", "Lib", "Prog", "Tree"].map fun part =>
      (ns ++ Name.mkSimple ("rlp" ++ part ++ "7"), ns ++ Name.mkSimple ((if part == "PC" then "tchPure" else "tch") ++ part ++ "2"))) ++
    [(`CaseStudies.AlloyRlp.Proofs.rlpMpl, ``tchMpl)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if let some (_, newName) := replacements.find? (fun p => p.1 == n) then
        some (.const newName us)
      else if n.getPrefix == ns && n.getString!.startsWith "rlpPC7_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "rlpPC7_" "tchPurePC2_")) us)
      else none
    | _ => none
  for (source, target) in [(`u64slow_empty, `appendU64Slow_empty), (`u64slow_cons, `appendU64Slow_cons)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := ns ++ target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem appendU64Slow_ok [RlpTierCHeapPlaced] (bytes : List UInt8) :
    let prog := tchPurePC2.rebase tchPl2.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<8>")
      (scalarFallbackSpec 8 bytes) := by
  cases bytes with
  | nil => exact appendU64Slow_empty
  | cons first tail => exact appendU64Slow_cons first tail

def appendU64FallbackSpec (bytes : List UInt8) : Spec ScalarFallbackMemory :=
  { pre := (scalarFallbackSpec 8 bytes).pre
    post := fun x s0 sf =>
      (⌜ProofLib.NonSyscallPreserved s0 sf⌝ ∗ (scalarFallbackSpec 8 bytes).post x s0 sf) }

theorem appendU64Slow_process_ok [RlpTierCHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (tchPC2.rebase tchPl2.base (fun _ => none)) tchPl2.base
      (appendU64FallbackSpec bytes) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  have hpure := appendU64Slow_ok bytes
  dsimp only at hpure
  simp only [Program.fnAddr_rebase, tchPurePC2_fnOff_0x0, BitVec.add_zero] at hpure
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hpure x R s0 hpc hrun hpre hsp
    (hcl.of_base_code rfl rfl)
  rcases hout with ⟨hret, hcc, hpost⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · obtain ⟨hreal, hnsp⟩ := steps_lift_noSyscalls
      (prog := tchPC2.rebase tchPl2.base (fun _ => none))
      (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hs hret.2.2
    exact ⟨sf, hreal, Or.inl ⟨hret, hcc, Satisfies.mono (sepConj_mono_left
      (Entails.pure_right hnsp (Entails.refl _))) hpost⟩⟩
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

end CaseStudies.AlloyRlp.Proofs
