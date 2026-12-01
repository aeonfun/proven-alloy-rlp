module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItem
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullItems
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPush
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendInline
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadOne
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadTwo
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadThree
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadFour
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadFive
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadSix
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadSeven
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPayloadEight
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItems
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItem
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullByte
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullOne
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullTwo
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullThree
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullFour
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullFive
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullSix
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullSeven
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullEight
import all CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullItems

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedPurePC0 [RlpTierCHeapPlaced] : Program := nestedPC0.withSvc noSyscalls

/- Recheck the actual scalar and insertion instruction proofs with noSyscalls.
No allocation occurs within these segments; the distinct real growth calls
retain their standard-handler semantics. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 203).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedPC0_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedPurePC0_rebase_fetch_" ++ suffix)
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
    [`tierCVecU64_append_push,
     `tierCVecU64_append_after_grow,
     `tierCVecU64_append_inline_one,
     `tierCVecU64_append_inline_payload_one,
     `tierCVecU64_append_inline_payload_two,
     `tierCVecU64_append_inline_payload_three,
     `tierCVecU64_append_inline_payload_four,
     `tierCVecU64_append_inline_payload_five,
     `tierCVecU64_append_inline_payload_six,
     `tierCVecU64_append_inline_payload_seven,
     `tierCVecU64_append_inline_payload_eight,
     `tierCVecU64_append_inline_of_decode,
     `tierCVecU64_append_item_of_decode,
     `tierCVecU64_append_full_one,
     `tierCVecU64_append_full_payload_one,
     `tierCVecU64_append_full_payload_two,
     `tierCVecU64_append_full_payload_three,
     `tierCVecU64_append_full_payload_four,
     `tierCVecU64_append_full_payload_five,
     `tierCVecU64_append_full_payload_six,
     `tierCVecU64_append_full_payload_seven,
     `tierCVecU64_append_full_payload_eight,
     `tierCVecU64_append_full_of_decode]

  let renamed := leaves.map fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedPC0 then some (.const ``nestedPurePC0 us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC0_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC0_" "nestedPurePC0_")) us)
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
