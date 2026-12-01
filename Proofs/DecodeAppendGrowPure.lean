module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFinishGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendGrow
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendFinishGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

def tchPurePC7 [RlpTierCHeapPlaced] : Program := tchPC7.withSvc noSyscalls
def tchPurePC8 [RlpTierCHeapPlaced] : Program := tchPC8.withSvc noSyscalls
def tchPurePC40 [RlpTierCHeapPlaced] : Program := tchPC40.withSvc noSyscalls

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (index, count) in [(7,26),(8,64),(40,1)] do
    let indexString := toString index
    for suffix in #["base"] ++ (List.range count).toArray.map
        (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
      let source := ns ++ Name.mkSimple ("tchPC" ++ indexString ++ "_rebase_fetch_" ++ suffix)
      let target := ns ++ Name.mkSimple ("tchPurePC" ++ indexString ++ "_rebase_fetch_" ++ suffix)
      if !((← getEnv).contains source) then continue
      liftTermElabM do
        let ci ← getConstInfo source
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc
            #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let prf ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs]
          let value ← mkLambdaFVars xs prf
          let type ← inferType value
          addDecl (.thmDecl { name := target, levelParams := [], type, value })
  let names := ["append_grow_enter", "append_grow_return", "append_finish_realloc_enter",
    "append_finish_alloc_enter", "append_finish_return", "append_alloc_marker", "append_finish_alloc_request"]
  let replacements := names.map fun s => (ns ++ Name.mkSimple s, ns ++ Name.mkSimple (s ++ "_pure"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if let some (_, target) := replacements.find? (fun p => p.1 == n) then some (.const target us)
      else if n == ``tchPC7 then some (.const ``tchPurePC7 us)
      else if n == ``tchPC8 then some (.const ``tchPurePC8 us)
      else if n == ``tchPC40 then some (.const ``tchPurePC40 us)
      else if n.getPrefix == ns &&
          (["tchPC7_", "tchPC8_", "tchPC40_"].any (fun pfx => n.getString!.startsWith pfx)) then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC" "tchPurePC")) us)
      else none
    | _ => none
  for (source, target) in replacements do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

/-- Whole-segment lifting retains real memory permissions and allocation
accounting across every ordinary instruction in the growth protocols. -/
theorem append_segment_preserved {prog : Program} {target : BitVec 64} {s0 : State}
    {P Q : SepProp} {inv : State → Prop}
    (hno : ∀ pc, prog.externAt? pc = none) (hsvc : prog.svc = Syscall.standard)
    (hpure : SepWP (prog.withSvc noSyscalls) target s0 P (sepPost inv Q)) :
    SepWP prog target s0 P (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ inv sf) Q) :=
  SepWP.mono (SepWP.lift_noSyscalls hno hpure hsvc)
    (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)

theorem appendGrow7_noHooks [RlpTierCHeapPlaced] :
    ∀ pc, (tchPC7.rebase tchPl7.base (fun _ => none)).externAt? pc = none :=
  fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
theorem appendGrow8_noHooks [RlpTierCHeapPlaced] :
    ∀ pc, (tchPC8.rebase tchPl8.base (fun _ => none)).externAt? pc = none :=
  fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
theorem appendGrow40_noHooks [RlpTierCHeapPlaced] :
    ∀ pc, (tchPC40.rebase tchPl40.base (fun _ => none)).externAt? pc = none :=
  fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (name, block) in [("append_grow_enter",7), ("append_grow_return",7),
      ("append_finish_realloc_enter",8), ("append_finish_alloc_enter",8),
      ("append_finish_return",8), ("append_alloc_marker",40), ("append_finish_alloc_request",8)] do
    let source := ns ++ Name.mkSimple name
    let pureName := ns ++ Name.mkSimple (name ++ "_pure")
    let target := ns ++ Name.mkSimple (name ++ "_preserved")
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs _ => do
        let hno := mkApp (mkConst (ns ++ Name.mkSimple ("appendGrow" ++ toString block ++ "_noHooks"))) xs[0]!
        let hsvc ← mkEqRefl (mkConst ``Syscall.standard)
        let hpure := mkAppN (mkConst pureName) xs
        let prf ← mkAppM ``append_segment_preserved #[hno, hsvc, hpure]
        let value ← mkLambdaFVars xs prf
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })

end CaseStudies.AlloyRlp.Proofs
