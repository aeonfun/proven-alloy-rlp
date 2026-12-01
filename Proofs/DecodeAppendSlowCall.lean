module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSlowProcess
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendSlowProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let suffixes := ["empty_proc", "cons_proc", "full_process_ok"]
  let names := suffixes.map fun s => (ns ++ Name.mkSimple ("appendU64Slow_" ++ s),
    ns ++ Name.mkSimple ("appendU64Slow_" ++ s ++ "_pure"))
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``tchPC2 then some (.const ``tchPurePC2 us)
      else if let some (_, target) := names.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "tchPC2_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "tchPC2_" "tchPurePC2_")) us)
      else none
    | _ => none
  for (source, target) in names do
    let .thmInfo ci ← getConstInfo source | throwError "expected a checked theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem appendU64Slow_pure_cross [RlpTierCHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl2.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendU64SlowProcSpec bytes)) := by
  have hcl : subroutine_ok
      (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 2 (fun _ => none) (fun _ => none) noSyscalls)
      tchPl2.base (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl (appendU64SlowProcSpec bytes)) := by
    change subroutine_ok (tchPurePC2.rebase tchPl2.base (fun _ => none)) tchPl2.base _
    exact subroutine_ok_mono_entails (appendU64Slow_full_process_ok_pure bytes)
      (fun _ _ => by
        dsimp [MultiPlacedLib.withCodeLoaded]
        rw [sepConj_comm]
        exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block_hooks (by decide) hcl
    (by intro pc; rw [MultiPlacedLib.externAt?_blockProgram_none]
        change none = (tchPurePC0.rebase tchPl0.base (fun _ => none)).externAt? pc
        exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm) rfl

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

/-- The real outlined BL and error continuation. The local cursor may be
clobbered by the slow callee; every vector word remains in the frame. -/
theorem appendCore_slow_call_pure [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p : BitVec 64)
    (hf : ScalarFallback 8 bytes) (hb : bytes.length < 2^64)
    (hptr : p.toNat + bytes.length ≤ 2^64) (hfloor : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = tchPl0.base + 552#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
        inputBytes p bytes ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (u8SlowTag bytes) ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p bytes ∗ memRegion (s0.sp + 8#64) 16 ∗
          memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)) := by
  apply SepWP.pure_elim
  intro hcl
  wp_conv_pre => rw [memRegion_split (s0.sp + 24#64) 16 8 (by decide)]
  wp_cut_codeLoaded
  wp_steps
  have hcall : tchPl0.base + 564#64 +
      (tchPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" - tchPl0.base - 564#64) =
        tchPl2.base := by
    have ha := appendU64Slow_address 0
    change tchPl0.ρ _ = _ at ha
    rw [ha]; bv_arith
  simp only [hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_call (appendU64Slow_pure_cross bytes) ⟨p, s0.sp + 8#64, s0.sp + 24#64, s0.sp⟩
  have htag := (scalar_fallback_model 8 (by decide) bytes hf).2
  have htagNz : BitVec.ofNat 64 (u8SlowTag bytes) + 1#64 ≠ 0#64 := by bv_arith
  wp_conv_pre => rw [memRegion_eight (s0.sp + 40#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro lengthWord
  wp_conv_pre => rw [memRegion_eight (s0.sp + 32#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro detailWord
  unfold MallocngProcPreserved
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split (s0.sp + 24#64) 8 16 (by decide),
    memRegion_split (s0.sp + 24#64 + 8#64) 8 8 (by decide)]
  wp_done

end CaseStudies.AlloyRlp.Proofs
