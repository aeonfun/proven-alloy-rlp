module

public import CaseStudies.AlloyRlp.Proofs.TierCStrModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tc 7 alloyRlpTierCMultiLib RlpTierCPlaced 30 rebase rho sub [0 → 116]
def strLengthCharSyms := sym_chars_of% tcProg7
theorem strLengthSyms_eq : tcLib7.text.symbols = toStringSymbols strLengthCharSyms := rfl
theorem strLengthSyms_fresh : allFreshCharSymbols strLengthCharSyms = true := by decide
gen_placed_fnOffs tcPC7 tcLib7 strLengthCharSyms strLengthSyms_eq strLengthSyms_fresh

arm64_proof_prelude
set_option maxHeartbeats 8000000

theorem strLength_placed [RlpTierCPlaced] (bytes : List UInt8) :
    let prog := tcPC7.rebase tcPl7.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_str")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
          bytes [] (fun _ => (strLength bytes, [])))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, a.input), (.x1, BitVec.ofNat 64 bytes.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp)
  have hb : bytes.length < 2^64 := by omega
  have hmaplen : (bytes.map UInt8.toBitVec).length = bytes.length := by simp
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytes_nil]
  wp_conv_pre => rw [tc_str_data]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have hcall : tcPl7.base + 16#64 +
      (TierCUtf8.fuPl1.base - tcPl7.base - 16#64) = TierCUtf8.fuPl1.base := by bv_lin
  have haddr : tcPl7.ρ "core::str::converts::from_utf8" = TierCUtf8.fuPl1.base :=
    tc_utf8_address 7
  simp only [haddr, hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_conv_pre =>
    rw [memRegion_split (a.sp - 4096#64) 4056 24 (by decide),
      show a.sp - 4096#64 + BitVec.ofNat 64 4056 = a.sp - 40#64 by bv_lin,
      tc_sret_region]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro b18
  apply SepWP.exists_elim; intro b20
  have hutf8 := TierCUtf8.coreFromUtf8RO_ok RlpTierCPlaced.placeable
    (P := tcPC7.rebase tcPl7.base (fun _ => none))
    (by intro k hk; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  wp_call hutf8 (a.input, a.sp - 40#64, bytes.map UInt8.toBitVec, b18, b20)
  cases hutf : VerifiedLibraries.RustStd.runUtf8Validation (bytes.map UInt8.toBitVec) with
  | ok value =>
    cases value
    have hv := (utf8_model bytes 0).mp hutf
    simp only [strLength, hv, ↓reduceIte]
    wp_conv_pre => dsimp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
    by_cases hn : bytes.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
      by_cases hl : b.toNat < 128
      all_goals
        simp only [bytesLength, encodeBytes, hl, ↓reduceIte, List.map_cons,
          List.map_nil, List.length_cons, List.length_nil, pointsToBytesRO_cons,
          pointsToBytesRO_nil, sepConj_emp]
        wp_steps
        repeat' (wp_step; wp_steps)
        rw [memRegion_split_sub a.sp 4096 4056 40,
          memRegion_split_sub a.sp 40 8 32, memRegion_split_sub a.sp 32 8 24,
          memRegion_split_sub a.sp 24 8 16, memRegion_split_sub a.sp 16 8 8]
        simp only [tc_str_data]
        wp_done
    · have hm : bytesLength bytes = headerLength ⟨false, bytes.length⟩ + bytes.length := by
        simp only [bytesLength, encodeBytes_not_one bytes hn, List.length_append, headerLength]
      rw [hm]
      by_cases hs : bytes.length < 56
      · rw [headerLength_short false bytes.length hs]
        wp_steps
        repeat' (wp_step; wp_steps)
        rw [memRegion_split_sub a.sp 4096 4056 40,
          memRegion_split_sub a.sp 40 8 32, memRegion_split_sub a.sp 32 8 24,
          memRegion_split_sub a.sp 24 8 16, memRegion_split_sub a.sp 16 8 8]
        simp only [tc_str_data]
        wp_done
      · have hnz : (BitVec.ofNat 64 bytes.length).toNat ≠ 0 := by bv_arith
        have hlog : bytes.length.log2 < 64 := (Nat.log2_lt (by omega)).2 hb
        have hshift := clz_bytes (BitVec.ofNat 64 bytes.length) hnz
        have hvn : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by bv_arith
        simp only [hvn] at hshift
        rw [headerLength_long false bytes.length (by omega)]
        wp_steps
        repeat' (wp_step; wp_steps)
        rw [memRegion_split_sub a.sp 4096 4056 40,
          memRegion_split_sub a.sp 40 8 32, memRegion_split_sub a.sp 32 8 24,
          memRegion_split_sub a.sp 24 8 16, memRegion_split_sub a.sp 16 8 8]
        simp only [tc_str_data]
        wp_done
  | error error =>
    have hv : ¬Utf8Valid bytes := by
      intro good
      have hh := (utf8_model bytes 0).mpr good
      simp only [VerifiedLibraries.RustStd.runUtf8Validation] at hutf
      rw [hutf] at hh
      contradiction
    simp only [strLength, hv, ↓reduceIte, tierCFailure]
    wp_conv_pre => dsimp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
    sep_frame_apply (SepWP.weaken_left (tc_str_error_len_region (a.sp - 24#64) error.error_len))
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4056 40,
      memRegion_split_sub a.sp 40 8 32, memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 2 22, memRegion_split_sub a.sp 22 2 20,
      memRegion_split_sub a.sp 20 4 16, memRegion_split_sub a.sp 16 8 8]
    simp only [tc_str_data]
    wp_done

theorem strLength_ok : LengthStrCorrect := by
  intro bytes
  refine ⟨by decide, 7, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := strLength_placed bytes
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_length_str" = tcPl7.base := by
    have hlook : lookupBlockSym "rlp_length_str" alloyRlpTierCMultiLib.blocks =
        some (7, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcPl7, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcPC7.rebase tcPl7.base (fun _ => none)) tcPl7.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (tierCCallSpec tcMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
        bytes [] (fun _ => (strLength bytes, []))))
  simpa only [Program.fnAddr_rebase, tcPC7_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
