module

public import CaseStudies.AlloyRlp.Proofs.TierCStrModel
public import CaseStudies.AlloyRlp.Proofs.TierCMemcpy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tc 4 alloyRlpTierCMultiLib RlpTierCPlaced 90 rebase rho sub [0 → 356]
def strEncodeCharSyms := sym_chars_of% tcProg4
theorem strEncodeSyms_eq : tcLib4.text.symbols = toStringSymbols strEncodeCharSyms := rfl
theorem strEncodeSyms_fresh : allFreshCharSymbols strEncodeCharSyms = true := by decide
gen_placed_fnOffs tcPC4 tcLib4 strEncodeCharSyms strEncodeSyms_eq strEncodeSyms_fresh

theorem strEncode_memcpy_cross [RlpTierCPlaced] :
    subroutine_ok (tcPC4.rebase tcPl4.base (fun _ => none)) (tcMpl.base 12)
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpySpec) :=
  tc_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

theorem strEncode_memcpyRO_cross [RlpTierCPlaced] :
    subroutine_ok (tcPC4.rebase tcPl4.base (fun _ => none)) (tcMpl.base 12)
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpyROSpec) := by
  have h := nonHeapMemcpyRO_ok_of_hasWords
    (alloyRlpTierCMultiLib.blockProgram tcMpl 12) (tcMpl.base 12)
    (by intro pc; exact PlacedLib.externAt?_program_none _ _ _) tc_memcpy_words
  have hcl := subroutine_ok_mono_entails h (spec' :=
      alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpyROSpec)
    (fun _ _ => by
      dsimp [MultiPlacedLib.withCodeLoaded]
      rw [sepConj_comm]
      exact Entails.pure_left fun _ => Entails.refl _)
    (fun _ _ _ => Entails.refl _)
  exact MultiPlacedLib.subroutine_ok_of_block (by decide) hcl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem strEncode_memcpy_address [RlpTierCPlaced] :
    tcPl4.ρ "memcpy" = tcMpl.base 12 := by
  have h : lookupBlockSym "memcpy" alloyRlpTierCMultiLib.blocks = some (12, 0) := by decide
  simp [tcPl4, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem strEncode_call [RlpTierCPlaced] (off : BitVec 64) :
    tcPl4.base + off + (tcMpl.base 12 - tcPl4.base - off) = tcMpl.base 12 := by bv_lin

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

macro "strEncode_restore " m:ident : tactic =>
  `(tactic| (
    rw [memRegion_split_sub ($m).sp 4096 4000 96,
      memRegion_split_sub ($m).sp 96 8 88, memRegion_split_sub ($m).sp 88 8 80,
      memRegion_split_sub ($m).sp 80 8 72, memRegion_split_sub ($m).sp 72 8 64,
      memRegion_split_sub ($m).sp 64 8 56, memRegion_split_sub ($m).sp 56 8 48,
      memRegion_split_sub ($m).sp 48 8 40, memRegion_split_sub ($m).sp 40 8 32,
      memRegion_split_sub ($m).sp 32 8 24, memRegion_split_sub ($m).sp 24 8 16,
      memRegion_split_sub ($m).sp 16 8 8]
    simp only [tc_str_data]
    wp_done))

theorem strEncode_placed [RlpTierCPlaced] (bytes initial : List UInt8) :
    let prog := tcPC4.rebase tcPl4.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_str")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
            (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
          bytes initial (fun _ => encodeStrInto bytes initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, a.input), (.x1, BitVec.ofNat 64 bytes.length),
      (.x2, a.output), (.x3, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp)
  have hx2 := hargs (.x2, a.output) (by simp)
  have hx3 := hargs (.x3, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^63 := by omega
  have hbs : bytes.length < 2^63 := by omega
  have hmaplen : (bytes.map UInt8.toBitVec).length = bytes.length := by simp
  simp only [scratchBytes, inputBytes]
  wp_conv_pre => rw [tc_str_data]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have haddr : tcPl4.ρ "core::str::converts::from_utf8" = TierCUtf8.fuPl1.base :=
    tc_utf8_address 4
  have hcall : tcPl4.base + 36#64 +
      (TierCUtf8.fuPl1.base - tcPl4.base - 36#64) = TierCUtf8.fuPl1.base := by bv_lin
  simp only [haddr, hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  wp_conv_pre =>
    rw [memRegion_split (a.sp - 4096#64) 4000 32 (by decide),
      show a.sp - 4096#64 + BitVec.ofNat 64 4000 = a.sp - 96#64 by bv_lin,
      memRegion_split (a.sp - 96#64) 24 8 (by decide), tc_sret_region]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro b18
  apply SepWP.exists_elim; intro b20
  have hutf8 := TierCUtf8.coreFromUtf8RO_ok RlpTierCPlaced.placeable
    (P := tcPC4.rebase tcPl4.base (fun _ => none))
    (by intro k hk; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  apply MultiPlacedLib.seq_codeLoaded (mid := tcPl4.base + 40#64) hcl_m
  wp_call hutf8 (a.input, a.sp - 96#64, bytes.map UInt8.toBitVec, b18, b20)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_valid
  cases hutf : VerifiedLibraries.RustStd.runUtf8Validation (bytes.map UInt8.toBitVec) with
  | ok value =>
    cases value
    have hv := (utf8_model bytes 0).mp hutf
    simp only [encodeStrInto, hv, ↓reduceIte]
    wp_conv_pre => dsimp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
    wp_steps
    by_cases hone : bytes.length = 1
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hone
      have hro : pointsToBytesRO a.input [b.toBitVec] = pointsTo8RO a.input b.toBitVec := by
        simp only [pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
      by_cases hl : b.toNat < 128
      all_goals
        simp only [List.map_cons, List.map_nil, hro, List.length_cons, List.length_nil] at hmaplen ⊢
        by_cases hfit : (encodeBytes [b]).length ≤ initial.length
        · sep_frame_apply (SepWP.weaken_left
            (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
              (encodeBytes [b]).length (by simpa only [List.length_map] using hfit)))
          simp only [encodeBytes, hl, ↓reduceIte, List.length_cons, List.length_nil] at hfit ⊢
          wp_conv_pre => simp only [sepConj_assoc]
          try (wp_conv_pre => rw [memRegion_split a.output 1 1 (by decide)])
          wp_cut_codeLoaded
          wp_steps
          repeat' (wp_step; wp_steps)
          apply SepWP.done
          · wp_norm_lhs
          · wp_norm_lhs
          intro hcl_m
          wp_conv_pre => rw [← hro]
          have hbl : [b.toBitVec].length = 1 := rfl
          first
          | wp_call strEncode_memcpyRO_cross (a.output, a.input, [b.toBitVec])
          | wp_call strEncode_memcpyRO_cross (a.output + 1#64, a.input, [b.toBitVec])
          wp_steps
          repeat' (wp_step; wp_steps)
          simp [encodeInto, hfit, pointsToBytes_cons, ← List.map_drop]
          strEncode_restore a
        · simp only [encodeInto, hfit, ↓reduceIte]
          simp only [encodeBytes, hl, ↓reduceIte, List.length_cons, List.length_nil] at hfit ⊢
          wp_steps
          repeat' (wp_step; wp_steps)
          strEncode_restore a
    · by_cases hs : bytes.length < 56
      · have hn : bytes.length ≠ 1 := hone
        have hlength : (encodeBytes bytes).length = bytes.length + 1 := by
          simp [encodeBytes_short bytes hn hs]
        by_cases hfit : bytes.length + 1 ≤ initial.length
        · sep_frame_apply (SepWP.weaken_left
            (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
              (bytes.length + 1) (by simpa only [List.length_map] using hfit)))
          wp_conv_pre => simp only [sepConj_assoc]
          wp_conv_pre => rw [memRegion_split' (n := 1) (k := bytes.length) (by omega) rfl (by omega)]
          wp_cut_codeLoaded
          wp_steps
          repeat' (wp_step; wp_steps)
          apply SepWP.done
          · wp_norm_lhs
          · wp_norm_lhs
          intro hcl_m
          have hdl : (bytes.map UInt8.toBitVec).length = bytes.length := by simp only [List.length_map]
          wp_call strEncode_memcpyRO_cross (a.output + 1#64, a.input, bytes.map UInt8.toBitVec)
          wp_steps
          repeat' (wp_step; wp_steps)
          wp_conv_pre => rw [bytes_short_prefix bytes.length hs]
          simp only [encodeInto, hfit, ↓reduceIte, encodeBytes_short bytes hn hs,
            List.map_append, List.map_cons, pointsToBytes_cons, pointsToBytes_append,
            List.length_map, List.length_cons, encode_byte_ofNat, ← List.map_drop, BitVec.ofNat_add]
          strEncode_restore a
        · simp only [encodeInto, hlength, hfit, ↓reduceIte]
          wp_steps
          repeat' (wp_step; wp_steps)
          strEncode_restore a
      · have hs : 56 ≤ bytes.length := by omega
        let size := BitVec.ofNat 64 bytes.length
        have hv : size.toNat = bytes.length := by dsimp only [size]; bv_arith
        have hn : size.toNat ≠ 0 := by omega
        have hl : bytes.length.log2 < 64 := by rw [← hv]; exact (Nat.log2_lt hn).2 size.isLt
        let k := 7 - bytes.length.log2 / 8
        have hk : k ≤ 7 := by omega
        have hshift : size.clz >>> 3 = BitVec.ofNat 64 k := by
          simpa only [hv] using clz_bytes size hn
        dsimp only [size] at hshift
        have hcmp : (56#64).ule (BitVec.ofNat 64 bytes.length) = true := by bv_arith
        have hhead :
            (if (56#64).ule (BitVec.ofNat 64 bytes.length) = true then
              9#64 - (BitVec.ofNat 64 bytes.length).clz >>> 3 else 1#64) =
              BitVec.ofNat 64 (9 - k) := by
          rw [hcmp]
          simp only [↓reduceIte, hshift]
          bv_arith
        have hwidth : bytes.length.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
        have hlength : (encodeBytes bytes).length = 9 - k + bytes.length := by
          rw [encodeBytes_not_one bytes (by omega), List.length_append]
          change headerLength _ + _ = _
          rw [headerLength_long false bytes.length hs]
          omega
        have hmodel : (encodeBytes bytes).map UInt8.toBitVec =
            BitVec.ofNat 8 (183 + (8 - k)) ::
              ((unpack64 (rev64 size)).drop k ++ bytes.map UInt8.toBitVec) := by
          rw [encodeBytes_not_one bytes (by omega), List.map_append]
          have hm := encodeHeader_long_bytes false size (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte, hv, hwidth] at hm
          rw [hm]
          rfl
        by_cases hfit : 9 - k + bytes.length ≤ initial.length
        · sep_frame_apply (SepWP.weaken_left
            (output_prefix_memRegion a.output (initial.map UInt8.toBitVec)
              (9 - k + bytes.length) (by simpa only [List.length_map] using hfit)))
          wp_conv_pre => simp only [sepConj_assoc]
          wp_conv_pre => rw [memRegion_split' (n := 1) (k := 8 - k + bytes.length)
            (by omega) rfl (by omega), memRegion_split' (b := a.output + 1#64)
            (n := 8 - k) (k := bytes.length)
            (by omega) rfl (by omega)]
          wp_cut_codeLoaded
          wp_steps
          repeat' (wp_step; wp_steps)
          apply SepWP.done
          · wp_norm_lhs
          · wp_norm_lhs
          intro hcl_m
          have hsrclen : (unpack64 (rev64 size)).length = 8 := rfl
          have hdl : ((unpack64 (rev64 size)).drop k).length = 8 - k := by
            rw [List.length_drop, hsrclen]
          have hsource := pointsToBytes_take_drop (a.sp - 72#64) k (unpack64 (rev64 size))
            (by rw [hsrclen]; omega)
          wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (a.sp - 72#64) (rev64 size), hsource]
          apply MultiPlacedLib.seq_codeLoaded (mid := tcPl4.base + 328#64) hcl_m
          wp_call strEncode_memcpy_cross
            (a.output + 1#64, a.sp - 72#64 + BitVec.ofNat 64 k, (unpack64 (rev64 size)).drop k)
          apply SepWP.done
          · wp_norm_lhs
          · wp_norm_lhs
          intro hcl_payload
          wp_steps
          repeat' (wp_step; wp_steps)
          apply SepWP.bytes_join (a.sp - 72#64) (a.sp - 72#64 + BitVec.ofNat 64 k)
            (unpack64 (rev64 size))
            (xs := (unpack64 (rev64 size)).take k) (ys := (unpack64 (rev64 size)).drop k)
            (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
            (heq := List.take_append_drop k (unpack64 (rev64 size)))
          apply SepWP.bytes_memRegion (a.sp - 72#64) 8 (hn := hsrclen)
          have hbl : (bytes.map UInt8.toBitVec).length = bytes.length := by simp only [List.length_map]
          wp_call strEncode_memcpyRO_cross
            (a.output + 1#64 + BitVec.ofNat 64 (8 - k), a.input, bytes.map UInt8.toBitVec)
          wp_steps
          repeat' (wp_step; wp_steps)
          wp_conv_pre => rw [bytes_long_prefix k hk]
          simp only [encodeInto, hlength, hfit, ↓reduceIte, List.map_append, hmodel, ← List.map_drop]
          simp [pointsToBytes_cons, pointsToBytes_append, hdl, BitVec.ofNat_add]
          wp_conv_pre =>
            rw [show a.output + (BitVec.ofNat 64 (9 - k) + BitVec.ofNat 64 bytes.length) =
              a.output + 1#64 + BitVec.ofNat 64 (8 - k) + BitVec.ofNat 64 bytes.length from by
                rw [show 9 - k = 1 + (8 - k) by omega, BitVec.ofNat_add]
                simp only [BitVec.add_assoc]]
          strEncode_restore a
        · simp only [encodeInto, hlength, hfit, ↓reduceIte]
          wp_steps
          repeat' (wp_step; wp_steps)
          strEncode_restore a
  | error error =>
    have hv : ¬Utf8Valid bytes := by
      intro good
      have hh := (utf8_model bytes 0).mpr good
      simp only [VerifiedLibraries.RustStd.runUtf8Validation] at hutf
      rw [hutf] at hh
      contradiction
    simp only [encodeStrInto, hv, ↓reduceIte, tierCFailure]
    wp_conv_pre => dsimp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
    sep_frame_apply (SepWP.weaken_left (tc_str_error_len_region (a.sp - 80#64) error.error_len))
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4000 96,
      memRegion_split_sub a.sp 96 8 88, memRegion_split_sub a.sp 88 8 80,
      memRegion_split_sub a.sp 80 2 78, memRegion_split_sub a.sp 78 2 76,
      memRegion_split_sub a.sp 76 4 72, memRegion_split_sub a.sp 72 8 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    simp only [tc_str_data]
    wp_done

theorem strEncode_ok : EncodeStrCorrect := by
  intro bytes initial
  refine ⟨by decide, 4, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := strEncode_placed bytes initial
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_encode_str" = tcPl4.base := by
    have hlook : lookupBlockSym "rlp_encode_str" alloyRlpTierCMultiLib.blocks =
        some (4, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcPl4, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcPC4.rebase tcPl4.base (fun _ => none)) tcPl4.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (tierCCallSpec tcMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        bytes initial (fun _ => encodeStrInto bytes initial)))
  simpa only [Program.fnAddr_rebase, tcPC4_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
