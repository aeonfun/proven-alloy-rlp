module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeader
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendCoreEmptyListSpec (tail : List UInt8) : Spec AppendCoreMemory where
  pre := (appendCoreHeaderSpec (192 :: tail) (2^64 - 1)).pre
  post := fun m s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
    inputBytes m.input (192 :: tail) ∗ (m.cursor ↦₆₄ (m.input + 1#64)) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
    (m.output ↦₆₄ (-1#64)) ∗ memRegion (m.output + 8#64) 16 ∗
    memRegion (m.sp - 112#64) 112

/-- The empty list returns success and preserves the precise advanced outer
cursor needed by the wrapper's consumed-byte calculation. No vector word or
allocation byte is inspected or changed. -/
theorem appendCore_emptyList_precise [RlpTierCHeapPlaced] (tail : List UInt8) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreEmptyListSpec tail) := by
  dsimp only
  wp_entry
  have hlenpos : 0 < (192 :: tail : List UInt8).length := by simp
  have hbound : (192 :: tail : List UInt8).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (192 :: tail : List UInt8).length ≠ 0#64 := by bv_arith
  have hremaining : (0#64).ule (BitVec.ofNat 64 (192 :: tail : List UInt8).length - 1#64) = true := by bv_arith
  have hzeroSize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (UInt8.toBitVec 192) + 64#32) &&&
      255#64 = 0#64 := by decide
  have hcount : BitVec.ofNat 64 (192 :: tail : List UInt8).length - 1#64 =
      BitVec.ofNat 64 tail.length := by simp only [List.length_cons]; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  append_header_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split_sub a.sp 112 48 64,
    memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40,
    memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  unfold MallocngProcPreserved
  wp_done

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``tchPC0 then some (.const ``tchPurePC0 us)
      else if n.getPrefix == ns && n.getString!.startsWith "tchPC0_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC0_" "tchPurePC0_")) us)
      else none
    | _ => none
  let .thmInfo ci ← getConstInfo ``appendCore_emptyList_precise
    | throwError "expected a checked theorem"
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `appendCore_emptyList_precise_pure
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
