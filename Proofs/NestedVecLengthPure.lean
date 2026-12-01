module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthLoop
import all CaseStudies.AlloyRlp.Proofs.NestedVecLength
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthCalls
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthChild
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedPurePC18 [RlpTierCHeapPlaced] : Program := nestedPC18.withSvc noSyscalls

/- Kernel-rechecked copies of the actual allocation-free instruction paths.
Lifting these to the standard handler supplies exact VM/process preservation.
The owned-copy helper and actual stock allocator calls remain separate. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 67).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedPC18_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedPurePC18_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected a fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let value ← mkLambdaFVars xs
          (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
        addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })
  let leaves : List Name :=
    [`nestedVec_length_byte, `nestedVec_length_bytes, `nestedVec_length_enter,
     `nestedVec_length_child_enter, `nestedVec_length_child_finish,
     `nestedVec_length_child_empty, `nestedVec_length_return,
     `nestedVec_length_child, `nestedVec_length_loop]
  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedPC18 then some (.const ``nestedPurePC18 us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC18_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC18_" "nestedPurePC18_")) us)
      else none
    | _ => none
  for (source, target) in renamed do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem: {source}"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
