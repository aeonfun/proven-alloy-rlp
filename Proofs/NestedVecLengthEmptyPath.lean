module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputEmpty
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthPure
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Empty nested length from real wrapper entry through the real owned-copy
helper and both saved frames to RET. No allocator call or success premise. -/
theorem nestedVec_length_empty [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl18.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 176#64) 176)
      (sepPost (fun sf => sf.readReg64 .x0 = 1#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (memRegion (s0.sp - 176#64) 176)) := by
  simp only [Reg.x1] at hx1
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 176 96 80, memRegion_split_sub s0.sp 80 8 72,
      memRegion_split_sub s0.sp 72 24 48, memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedInput_empty_ok (s0.sp - 72#64)
  wp_steps
  rw [memRegion_split_sub s0.sp 176 96 80, memRegion_split_sub s0.sp 80 8 72,
    memRegion_split_sub s0.sp 72 8 64, memRegion_split_sub s0.sp 64 8 56,
    memRegion_split_sub s0.sp 56 8 48, memRegion_split_sub s0.sp 48 8 40,
    memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
    memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  unfold CalleeSavedPreserved MallocngProcPreserved at *
  wp_done

/- The real no-allocation path also proves preservation of permissions,
physical availability and brk when lifted back to the standard handler. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let .thmInfo ci ← getConstInfo ``nestedVec_length_empty | throwError "expected theorem"
  let helpers :=
    [(``MultiPlacedLib.sepWP_call_block, ``heapU8Svc_call_block),
     (``MultiPlacedLib.sepWP_of_other_block, ``heapU8Svc_other_block),
     (``MultiPlacedLib.subroutine_ok_of_block, ``heapU8Svc_subroutine_of_block)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedPC18 then some (.const ``nestedPurePC18 us)
      else if n == ``nestedPC9 then some (.const ``nestedPurePC9 us)
      else if n == ``nestedInput_empty_ok then some (.const ``pure_nestedInput_empty_ok us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := helpers.find? (fun p => p.1 == n) then
        some (mkApp (.const target us) (mkConst ``noSyscalls))
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC18_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC18_" "nestedPurePC18_")) us)
      else none
    | _ => none
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `pure_nestedVec_length_empty
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
