module

public import CaseStudies.AlloyRlp.Proofs.RlpNewModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TCNew
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tcNew 8 alloyRlpTierCMultiLib RlpTierCPlaced 68 rebase rho sub [0 → 268]
def wrapperCharSyms := sym_chars_of% tcNewProg8
theorem wrapperSyms_eq : tcNewLib8.text.symbols = toStringSymbols wrapperCharSyms := rfl
theorem wrapperSyms_fresh : allFreshCharSymbols wrapperCharSyms = true := by decide
gen_placed_fnOffs tcNewPC8 tcNewLib8 wrapperCharSyms wrapperSyms_eq wrapperSyms_fresh

@[simp, arm64_norm, wp_norm] theorem new_address [RlpTierCPlaced] :
    tcNewPl8.ρ "<alloy_rlp::decode::Rlp>::new" = tcNewPl9.base := by
  have h : lookupBlockSym "<alloy_rlp::decode::Rlp>::new" alloyRlpTierCMultiLib.blocks =
      some (9, 0) := by decide
  simp [tcNewPl8, tcNewPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem new_table_address [RlpTierCPlaced] :
    tcNewPl8.ρ "alloy_rlp_verified:.rodata.rlp_new" =
      tcMpl.ρ "alloy_rlp_verified:.rodata.rlp_new" := by
  have h : lookupBlockSym "alloy_rlp_verified:.rodata.rlp_new" alloyRlpTierCMultiLib.blocks =
      none := by decide
  simp [tcNewPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

theorem new_ok [RlpTierCPlaced] (bytes : List UInt8) :
    subroutine_ok (alloyRlpTierCMultiLib.blockProgram tcMpl 9)
      tcNewPl9.base (newSpec bytes) := by
  have h : let prog := tcNewPC9.rebase tcNewPl9.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "<alloy_rlp::decode::Rlp>::new") (newSpec bytes) := by
    cases bytes with
    | nil => exact new_empty_ok
    | cons first tail => exact new_cons_ok first tail
  dsimp only at h
  simp only [Program.fnAddr_rebase, tcNewPC9_fnOff_0x0, BitVec.add_zero] at h
  simpa only [tcNewPC9, tcNewPl9, tcNewLib9, tcNewMpl, MultiPlacedLib.blockProgram,
    PlacedLib.program, Program.rebase] using h

theorem new_cross [RlpTierCPlaced] (bytes : List UInt8) :
    subroutine_ok (tcNewPC8.rebase tcNewPl8.base (fun _ => none)) tcNewPl9.base
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl (newSpec bytes)) := by
  have hcl := subroutine_ok_mono_entails (new_ok bytes)
    (spec' := alloyRlpTierCMultiLib.withCodeLoaded tcMpl (newSpec bytes))
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

macro "new_restore " m:ident : tactic =>
  `(tactic| (
    rw [memRegion_split_sub ($m).sp 4096 4032 64,
      memRegion_split_sub ($m).sp 64 8 56, memRegion_split_sub ($m).sp 56 8 48,
      memRegion_split_sub ($m).sp 48 8 40, memRegion_split_sub ($m).sp 40 8 32,
      memRegion_split_sub ($m).sp 32 8 24, memRegion_split_sub ($m).sp 24 8 16,
      memRegion_split_sub ($m).sp 16 8 8]
    wp_done))

theorem new_placed [RlpTierCPlaced] (bytes initial : List UInt8) :
    let prog := tcNewPC8.rebase tcNewPl8.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_new")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl (decoderArgs bytes) bytes initial
          (fun m => rlpNewResult m.input.toNat bytes initial) (initial.length = 16) 1 8)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 16 := by assumption
  have hb : bytes.length < 2^64 := by omega
  obtain ⟨w0, w1, hw, hp⟩ := exists_unpack64_of_length_16
    (bs := initial.map UInt8.toBitVec) (by simpa only [List.length_map] using hlen)
  simp only [scratchBytes]
  have hsp : 4096 ≤ a.sp.toNat := by change scratchBytes ≤ _; assumption
  have hstack : (a.sp - 56#64).toNat + 24 ≤ 2^64 := by bv_arith
  wp_conv_pre =>
    rw [hp, new_data, memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 24 32]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have hcall : tcNewPl8.base + 24#64 + (tcNewPl9.base - tcNewPl8.base - 24#64) =
      tcNewPl9.base := by bv_lin
  simp only [hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_call (new_cross bytes) (a.input, a.sp - 56#64)
  have hfields : payloadFields true bytes = sliceFields (rlpNew bytes) :=
    payloadFields_eq true bytes
  cases hd : rlpNew bytes with
  | error e =>
    have he := new_error_cases bytes e hd
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals
      wp_conv_pre => simp only [newOutput, hfields, hd, sliceFields, DecodeError.code,
        RlpError.code, newErrorTag, ↓reduceIte, Nat.reduceEqDiff]
      simp only [rlpNewResult, hd, DecodeError.code, RlpError.code, hp]
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [new_data]
      new_restore a
  | ok value =>
    rcases value with ⟨payload, consumed⟩
    have hbnd := new_bounds bytes payload consumed hd
    wp_conv_pre => simp only [newOutput, hfields, hd, sliceFields, ↓reduceIte]
    simp only [rlpNewResult, hd]
    rw [cursorRecord_bytes, Nat.add_sub_assoc hbnd.1, BitVec.ofNat_add]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [new_data]
    new_restore a

theorem rlpNew_ok : RlpNewCorrect := by
  intro bytes initial
  refine ⟨by decide, 8, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := new_placed bytes initial
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_new" = tcNewPl8.base := by
    have hlook : lookupBlockSym "rlp_new" alloyRlpTierCMultiLib.blocks = some (8, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcNewPl8, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcNewPC8.rebase tcNewPl8.base (fun _ => none)) tcNewPl8.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (tierCCallSpec tcMpl (decoderArgs bytes) bytes initial
        (fun m => rlpNewResult m.input.toNat bytes initial) (initial.length = 16) 1 8))
  simpa only [Program.fnAddr_rebase, tcNewPC8_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs.TCNew
