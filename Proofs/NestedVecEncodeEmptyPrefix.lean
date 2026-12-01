module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmptyReturn
public import CaseStudies.AlloyRlp.Proofs.NestedVecInputEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual empty encoder prefix, including its real owned-copy helper and
compiler marker. It reaches stock malloc with exactly a one-byte request. -/
theorem nestedVec_encode_empty_prefix [RlpTierCHeapPlaced] (s0 : State) (out : BitVec 64)
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 272#64) 272)
      (sepPost (fun sf => sf.sp = s0.sp - 176#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧
        sf.readReg64 .lr = nestedPl15.base + 248#64 ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x21 = 1#64 ∧ sf.readReg64 .x23 = 0#64 ∧
        sf.readReg64 .x24 = 8#64 ∧ sf.readReg64 .x25 = 8#64 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (nestedEncodeCopiedSaved (s0.sp - 176#64) s0 8#64 0 ∗
          memRegion (s0.sp - 272#64) 96)) := by
  simp only [Reg.x1, Reg.x2] at hx1 hx2
  have ha : s0.sp - 176#64 + 24#64 = s0.sp - 152#64 := by bv_arith
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 272 96 176, memRegion_split_sub s0.sp 176 80 96,
      memRegion_split_sub s0.sp 96 8 88, memRegion_split_sub s0.sp 88 8 80,
      memRegion_split_sub s0.sp 80 8 72, memRegion_split_sub s0.sp 72 8 64,
      memRegion_split_sub s0.sp 64 8 56, memRegion_split_sub s0.sp 56 8 48,
      memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8,
      memRegion_split (s0.sp - 176#64) 24 56 (by decide)]
    rw [ha, memRegion_split (s0.sp - 152#64) 24 32 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 40) hcl
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedInput_empty_ok (s0.sp - 152#64)
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold nestedEncodeCopiedSaved nestedEncodeSaveSlots MallocngProcPreserved at *
  wp_done

/- Recheck the actual allocation-free prefix to retain exact VM preservation
when composing its stock malloc call. No execution hook is installed. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let .thmInfo ci ← getConstInfo ``nestedVec_encode_empty_prefix | throwError "expected theorem"
  let helpers :=
    [(``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedPC15 then some (.const ``nestedPurePC15 us)
      else if n == ``nestedPC9 then some (.const ``nestedPurePC9 us)
      else if n == ``nestedPC40 then some (.const ``nestedPurePC40 us)
      else if n == ``nestedInput_empty_ok then some (.const ``pure_nestedInput_empty_ok us)
      else if n == ``nestedOuter_alloc_marker_ok then some (.const ``pure_nestedOuter_alloc_marker_ok us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC15_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC15_" "nestedPurePC15_")) us)
      else none
    | _ => none
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `pure_nestedVec_encode_empty_prefix
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
