module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthCalls
public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 9 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 76 rebase rho sub [0 → 300]

def nestedInputCharSyms := sym_chars_of% nestedProg9
theorem nestedInputSyms_eq : nestedLib9.text.symbols = toStringSymbols nestedInputCharSyms := rfl
theorem nestedInputSyms_fresh : allFreshCharSymbols nestedInputCharSyms = true := by decide
gen_placed_fnOffs nestedPC9 nestedLib9 nestedInputCharSyms nestedInputSyms_eq nestedInputSyms_fresh

def nestedInputEmptySpec : Spec (BitVec 64) where
  pre := fun out s0 =>
    ⌜s0.readReg64 .x0 = out ∧ s0.readReg64 .x2 = 0#64⌝ ∗
      memRegion (s0.sp - 96#64) 96 ∗ memRegion out 24
  post := fun out s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗
      memRegion (s0.sp - 96#64) 96 ∗
      (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ 8#64) ∗ ((out + 16#64) ↦₆₄ 0#64)

/-- The real owned-copy helper for an empty borrowed descriptor slice. Every
instruction runs, including the 96-byte saved frame and 24-byte RawVec result;
there is no allocation and no borrowed byte is read. -/
theorem nestedInput_empty_ok [RlpTierCHeapPlaced] :
    subroutine_ok (nestedPC9.rebase nestedPl9.base (fun _ => none)) nestedPl9.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl nestedInputEmptySpec) := by
  suffices ht : subroutine_ok (nestedPC9.rebase nestedPl9.base (fun _ => none))
      ((nestedPC9.rebase nestedPl9.base (fun _ => none)).fnAddr
        "alloy_rlp_verified::tier_c_heap::nested_input")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl nestedInputEmptySpec) by
    simpa only [Program.fnAddr_rebase, nestedPC9_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  have hx0 : s0.readReg64 .x0 = a := by assumption
  have hx2 : s0.readReg64 .x2 = 0#64 := by assumption
  simp only [Reg.x0, Reg.x2] at hx0 hx2
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 96 8 88, memRegion_split_sub s0.sp 88 8 80,
      memRegion_split_sub s0.sp 80 8 72, memRegion_split_sub s0.sp 72 8 64,
      memRegion_split_sub s0.sp 64 8 56, memRegion_split_sub s0.sp 56 8 48,
      memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8,
      memRegion_split a 8 16 (by decide), memRegion_split (a + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  rw [memRegion_split_sub s0.sp 96 8 88, memRegion_split_sub s0.sp 88 8 80,
    memRegion_split_sub s0.sp 80 8 72, memRegion_split_sub s0.sp 72 8 64,
    memRegion_split_sub s0.sp 64 8 56, memRegion_split_sub s0.sp 56 8 48,
    memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
    memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
    memRegion_split_sub s0.sp 16 8 8]
  unfold MallocngProcPreserved
  wp_done

def nestedPurePC9 [RlpTierCHeapPlaced] : Program := nestedPC9.withSvc noSyscalls

/- Recheck this exact helper path with noSyscalls to recover VM preservation
when composing it with the real standard-handler wrapper. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for suffix in #["base"] ++ (List.range 76).toArray.map
      (fun i => "0x" ++ String.ofList (Nat.toDigits 16 (4 * i))) do
    let source := ns ++ Name.mkSimple ("nestedPC9_rebase_fetch_" ++ suffix)
    let target := ns ++ Name.mkSimple ("nestedPurePC9_rebase_fetch_" ++ suffix)
    if !((← getEnv).contains source) then continue
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs ty => do
        let some (_, lhs, _) := ty.eq? | throwError "expected fetch equality"
        let hsvc ← mkAppM ``ProofLib.fetch_withSvc
          #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
        let value ← mkLambdaFVars xs
          (← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst source) xs])
        addDecl (.thmDecl { name := target, levelParams := [], type := ← inferType value, value })
  let .thmInfo ci ← getConstInfo ``nestedInput_empty_ok | throwError "expected theorem"
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedPC9 then some (.const ``nestedPurePC9 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC9_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC9_" "nestedPurePC9_")) us)
      else none
    | _ => none
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `pure_nestedInput_empty_ok
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
