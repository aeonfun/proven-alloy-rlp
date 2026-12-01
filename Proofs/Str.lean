module

public import CaseStudies.AlloyRlp.Proofs.PayloadContract
public import CaseStudies.AlloyRlp.Proofs.Utf8
public import CaseStudies.AlloyRlp.Proofs.Utf8Model
public import CaseStudies.AlloyRlp.Proofs.StrModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

@[simp, arm64_norm, wp_norm] theorem str_utf8_address [RlpPlaced] (i : Nat) :
    (alloyRlpMultiLib.blockPlacement rlpMpl i).ρ
      "core::str::converts::from_utf8" = Utf8.fuPl1.base := by
  have h : lookupBlockSym "core::str::converts::from_utf8"
      alloyRlpMultiLib.blocks = some (39, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h, Utf8.fuPl1]

@[simp, arm64_norm, wp_norm] theorem str_utf8_entry [RlpPlaced] :
    alloyRlpMultiLib.fnAddr rlpMpl VerifiedLibraries.RustStd.coreFromUtf8Sym =
      Utf8.fuPl1.base := by
  change rlpMpl.base 39 + 0#64 = rlpMpl.base 39
  bv_lin

@[simp, arm64_norm, wp_norm] theorem str_utf8_call [RlpPlaced] :
    rlpPl28.base + 56#64 +
      (rlpPl28.ρ "core::str::converts::from_utf8" - rlpPl28.base - 56#64) =
      Utf8.fuPl1.base := by
  have ha : rlpPl28.ρ "core::str::converts::from_utf8" = Utf8.fuPl1.base :=
    str_utf8_address 28
  rw [ha]
  bv_lin

def strWorkPre [RlpPlaced] (entry : State) (m : CallMemory) (bytes : List UInt8) : SepProp :=
  inputBytes m.input bytes ∗ memRegion m.output 32 ∗
    memRegion (m.sp - 4096#64) 4048 ∗
    ((m.sp - 48#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((m.sp - 40#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((m.sp - 32#64) ↦₆₄ entry.readReg64 (.gpr 22#5)) ∗
    ((m.sp - 24#64) ↦₆₄ entry.readReg64 (.gpr 21#5)) ∗
    ((m.sp - 16#64) ↦₆₄ entry.readReg64 (.gpr 20#5)) ∗
    ((m.sp - 8#64) ↦₆₄ entry.readReg64 (.gpr 19#5)) ∗
    alloyRlpMultiLib.dataInit rlpMpl

theorem str_sret (sp : BitVec 64) :
    memRegion (sp - 4096#64) 4048 =
      ∃∗ b18 : BitVec 16, ∃∗ b20 : BitVec 32,
        memRegion (sp - 72#64) 18 ∗
          ((sp - 72#64 + 18#64) ↦₁₆ b18) ∗
          ((sp - 72#64 + 20#64) ↦₃₂ b20) ∗
          memRegion (sp - 4096#64) 4024 := by
  rw [memRegion_split (sp - 4096#64) 4024 24 (by decide),
    show sp - 4096#64 + BitVec.ofNat 64 4024 = sp - 72#64 by bv_lin,
    memRegion_split (sp - 72#64) 18 6 (by decide),
    memRegion_split (sp - 72#64 + 18#64) 2 4 (by decide),
    show sp - 72#64 + 18#64 + BitVec.ofNat 64 2 = sp - 72#64 + 20#64 by bv_lin,
    memRegion_two, memRegion_four]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.antisymm
  · apply Entails.sepExists_elim; intro b20
    apply Entails.sepExists_elim; intro b18
    apply Entails.sepExists_right b18
    apply Entails.sepExists_right b20
    sep_entail
  · apply Entails.sepExists_elim; intro b18
    apply Entails.sepExists_elim; intro b20
    apply Entails.sepExists_right b20
    apply Entails.sepExists_right b18
    sep_entail

theorem str_error_len_region (p : BitVec 64) (len : Option (BitVec 8)) :
    VerifiedLibraries.RustStd.utf8ErrorLenAt p len ⊢ memRegion p 2 := by
  cases len with
  | none =>
    simp only [VerifiedLibraries.RustStd.utf8ErrorLenAt, sepExists_sepConj_right]
    apply Entails.sepExists_elim; intro pad
    sep_entail
  | some len =>
    simp only [VerifiedLibraries.RustStd.utf8ErrorLenAt]
    sep_entail

theorem str_flag32 (first : UInt8) :
    (247#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) =
      decide (248 ≤ first.toNat) := by
  cases first with
  | ofBitVec b =>
    revert b
    decide

theorem str_ult_ule (a b : BitVec 64) : a.ult b = !b.ule a := by
  rw [BitVec.ule_eq_not_ult, Bool.not_not]

arm64_proof_prelude
set_option maxHeartbeats 8000000

macro "str_return " slice:ident " using " fields:ident : tactic =>
  `(tactic| (
    wp_step
    wp_steps
    wp_step
    wp_step
    wp_steps
    simp only [← strFields_eq, $fields:ident]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, str_data, inputBytes]
    rw [$slice:ident]
    simp only [← List.map_drop, ← List.map_take, BitVec.ofNat_add]
    wp_done))

macro "str_call " m:ident entry:ident bytes:term " using " model:ident : tactic =>
  `(tactic| (
    apply SepWP.done
    · wp_norm_lhs
    · wp_norm_lhs
    intro hcl_m
    let off := (outputFields $bytes).2.2.1
    let size := (outputFields $bytes).2.1
    have hoff := congrArg (fun f : Nat × Nat × Nat × Nat => f.2.2.1) $model
    have hsize := congrArg (fun f : Nat × Nat × Nat × Nat => f.2.1) $model
    change off = _ at hoff
    change size = _ at hsize
    have hfit : off + size ≤ ($bytes).length := by
      simpa only [off, size, $model:ident] using str_payload_bound $model
    let payload := (($bytes).drop off).take size
    have hpaylen : payload.length = size := by
      simp only [payload, List.length_take, List.length_drop]
      omega
    have hpaylenmap : (payload.map UInt8.toBitVec).length = size := by
      simpa only [List.length_map] using hpaylen
    refine SepWP.weaken_pre (P' := strWorkPre $entry $m $bytes)
      (by simp only [strWorkPre, inputBytes, List.map_cons, pointsToBytesRO_cons]; sep_entail) ?_
    wp_conv_pre => rw [strWorkPre, str_data, str_sret]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim; intro b18
    apply SepWP.exists_elim; intro b20
    have hslice := pointsToBytesRO_split3 ($m).input (($bytes).map UInt8.toBitVec) off size
      (by simpa only [List.length_map] using hfit)
    wp_conv_pre =>
      rw [inputBytes, hslice]
      simp only [← List.map_drop, ← List.map_take]
    have hutf8 := Utf8.coreFromUtf8RO_ok RlpPlaced.placeable
      (P := rlpPC28.rebase rlpPl28.base (fun _ => none))
      (by intro k hk; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    wp_steps
    wp_call hutf8
      (($m).input + BitVec.ofNat 64 off, ($m).sp - 72#64,
        payload.map UInt8.toBitVec, b18, b20)
    cases hutf : VerifiedLibraries.RustStd.runUtf8Validation
        (payload.map UInt8.toBitVec) with
    | ok value =>
      cases value
      have hv := (utf8_model payload 0).mp hutf
      simp only [payload, off, size, $model:ident] at hv
      have hfields : strFields $bytes =
          (off, size, off + size, 0) := by
        simp only [strFields, $model:ident, ↓reduceIte, hv, off, size]
      wp_conv_pre => dsimp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
      str_return hslice using hfields
    | error error =>
      have hv : ¬Utf8Valid payload := by
        intro good
        have hh := (utf8_model payload 0).mpr good
        simp only [VerifiedLibraries.RustStd.runUtf8Validation] at hutf
        rw [hutf] at hh
        contradiction
      simp only [payload, off, size, $model:ident] at hv
      have hfields : strFields $bytes = (0, 0, 0, 11) := by
        simp only [strFields, $model:ident, ↓reduceIte, hv]
      wp_conv_pre => dsimp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
      wp_conv_pre => simp only [sepConj_assoc]
      refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_left (str_error_len_region _ _)))))) ?_
      str_return hslice using hfields
    ))

theorem str_empty [RlpPlaced] (initial : List UInt8) :
    let prog := rlpPC28.rebase rlpPl28.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_str")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeStr [] initial)) := by
  dsimp only
  wp_entry
  have hx0 := h_2 (.x0, a.input) (by simp [decoderArgs])
  have hx1 := h_2 (.x1, 0#64) (by simp [decoderArgs])
  have hx2 := h_2 (.x2, a.output) (by simp [decoderArgs])
  simp only [decodeStr, decodeBytes, decodeHeader, Except.mapError,
    Bind.bind, Except.bind, sliceFields, DecodeError.code, RlpError.code,
    List.map_nil, inputBytes, pointsToBytesRO_nil, emp_sepConj] at *
  have hlen : initial.length = 32 := h_1.trans (fourWords_length _)
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢
      memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_left hmem) ?_
  wp_conv_pre => simp only [scratchBytes]
  wp_steps
  wp_step
  wp_step
  wp_step
  wp_steps
  wp_step
  wp_step
  wp_steps
  rw [← outputWords_fourWords]
  simp only [outputWords, scratchBytes]
  wp_done

theorem str_literal [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hp : first.toNat < 128) :
    let prog := rlpPC28.rebase rlpPl28.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_str")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeStr (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hx0 := h_2 (.x0, a.input) (by simp [decoderArgs])
  have hx1 := h_2 (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := h_2 (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 32 := h_1.trans (fourWords_length _)
  have hbound : (first :: tail).length < 2^64 := by omega
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢
      memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_cut_codeLoaded
  wp_steps
  wp_step
  wp_step
  wp_step
  have hlen_pos : 0 < (first :: tail).length := by simp
  have hlen_ne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  wp_steps
  have hbit : first.toBitVec.getLsbD 7 = false := by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    exact decide_eq_false (by exact Nat.not_le.mpr hp)
  simp only [hbit, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  wp_steps
  have hmodel : outputFields (first :: tail) = (0, 1, 0, 0) := by
    simp [outputFields, decodeHeader, hp]
  str_call a s0 (first :: tail) using hmodel

macro "str_error " "using " model:ident : tactic =>
  `(tactic| (
    simp only [← strFields_eq, strFields, $model:ident, ↓reduceIte]
    rw [← outputWords_fourWords]
    simp only [outputWords, scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    wp_done))

open Lean Meta Elab Tactic in
elab "str_finish " m:ident entry:ident valid:ident first:ident " using " model:ident : tactic => withMainContext do
  let hm ← Term.elabTerm model none
  let ht ← instantiateMVars (← inferType hm)
  let some (_, lhs, _) ← matchEq? ht | throwError "expected header field equality"
  let bs ← Term.exprToSyntax lhs.getAppArgs[0]!
  let mut cmp ← `(True.intro)
  for decl in ← getLCtx do
    if decl.userName.eraseMacroScopes == `hcmpFit ||
        decl.userName.eraseMacroScopes == `hcmp then
      cmp ← Term.exprToSyntax (mkFVar decl.fvarId)
  let hv ← Term.elabTerm valid none
  let vt ← instantiateMVars (← inferType hv)
  let finish ← if vt.isAppOf ``Not then
    `(tactic| str_error using $model)
  else
    `(tactic| str_call $m $entry $bs using $model)
  evalTactic (← `(tactic| (
    have hcmpFinish := $cmp
    have hlongflag : (247#32).ult
        (BitVec.truncate 32 (BitVec.ofNat 64 ($first:ident).toNat)) =
        decide (248 ≤ ($first:ident).toNat) := str_flag32 $first
    by_cases hflag : 248 ≤ ($first:ident).toNat
    all_goals try simp only [hflag, ↓reduceIte] at $model:ident
    all_goals try simp only [hlongflag, hflag, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    all_goals wp_steps
    all_goals try simp only [str_ult_ule, hcmpFinish, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    all_goals wp_steps
    all_goals first
      | (exfalso; simpa [$model:ident] using $valid:ident)
      | $finish:tactic)))
macro "str_parse " m:ident entry:ident valid:ident first:ident tail:ident hp:ident : tactic =>
  `(tactic| (
    have hlen_pos : 0 < ($first:ident :: $tail:ident).length := by simp
    have hlen_ne : BitVec.ofNat 64 ($first:ident :: $tail:ident).length ≠ 0#64 := by bv_arith
    have hbit : ($first:ident).toBitVec.getLsbD 7 = decide (128 ≤ ($first:ident).toNat) := by
      rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
      rfl
    wp_steps
    wp_step
    wp_step
    wp_step
    wp_steps
    have hb : ($first:ident).toBitVec.getLsbD 7 = true :=
      hbit.trans (by simp only [show 128 ≤ ($first:ident).toNat by omega, decide_true])
    try simp only [hb, beq_self_eq_true, ↓reduceIte]
    wp_steps
    have hv : ($first:ident).toBitVec.toNat = ($first:ident).toNat := rfl
    have hu : ($first:ident).toNat < 256 := ($first:ident).toBitVec.isLt
    by_cases hs : ($first:ident).toNat ≤ 183
    · have hbr : (184#64).ule (BitVec.zeroExtend 64 ($first:ident).toBitVec) = false := by bv_arith
      try simp only [hbr, Bool.false_eq_true, ↓reduceIte]
      wp_steps
      have hsize : BitVec.zeroExtend 64 ($first:ident).toBitVec &&& 127#64 =
          BitVec.ofNat 64 (($first:ident).toNat - 128) := by bv_bits
      try simp only [hsize]
      by_cases hone : ($first:ident).toNat - 128 = 1
      · wp_steps
        cases $tail:ident with
        | nil =>
          try simp only [List.length_cons, List.length_nil] at *
          wp_steps
          have hmodel : outputFields [$first:ident] = (0, 0, 0, 1) := by
            simp [outputFields, decodeHeader, $hp:ident, hs, hone, explicitHeader, RlpError.code]
          str_finish $m $entry $valid $first using hmodel
        | cons second rest =>
          have htail : BitVec.ofNat 64 ($first:ident :: second :: rest).length - 1#64 ≠ 0#64 := by
            have htwo : 2 ≤ ($first:ident :: second :: rest).length := by simp
            bv_arith
          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
          wp_steps
          have hbit2 : second.toBitVec.getLsbD 7 = decide (128 ≤ second.toNat) := by
            rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
            rfl
          by_cases hsecond : second.toNat < 128
          · have hb2 : second.toBitVec.getLsbD 7 = false :=
              hbit2.trans (by simp only [show ¬128 ≤ second.toNat by omega, decide_false])
            try simp only [hb2, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            wp_steps
            have hmodel : outputFields ($first:ident :: second :: rest) = (0, 0, 0, 2) := by
              simp [outputFields, decodeHeader, $hp:ident, hs, hone, hsecond, RlpError.code]
            str_finish $m $entry $valid $first using hmodel
          · have hb2 : second.toBitVec.getLsbD 7 = true :=
              hbit2.trans (by simp only [show 128 ≤ second.toNat by omega, decide_true])
            try simp only [hb2, beq_self_eq_true, ↓reduceIte]
            wp_steps
            have hmodel : outputFields ($first:ident :: second :: rest) = (0, 1, 1, 0) := by
              simp [outputFields, decodeHeader, $hp:ident, hs, hone, hsecond, explicitHeader]
            str_finish $m $entry $valid $first using hmodel
      · have hne : (BitVec.truncate 32 (BitVec.ofNat 64 (($first:ident).toNat - 128)) != 1#32) = true := by
          bv_arith
        try simp only [hne, ↓reduceIte]
        by_cases hfit : 1 + (($first:ident).toNat - 128) ≤ ($first:ident :: $tail:ident).length
        · have hcmp : (BitVec.ofNat 64 (($first:ident).toNat - 128)).ule
              (BitVec.ofNat 64 ($first:ident :: $tail:ident).length - 1#64) = true := by bv_arith
          wp_steps
          have hmodel : outputFields ($first:ident :: $tail:ident) = (0, ($first:ident).toNat - 128, 1, 0) := by
            try simp only [outputFields, decodeHeader, $hp:ident, hs, hone, false_and,
              ↓reduceIte, explicitHeader, hfit, Bool.false_eq_true]
          str_finish $m $entry $valid $first using hmodel
        · have hcmp : (BitVec.ofNat 64 (($first:ident).toNat - 128)).ule
              (BitVec.ofNat 64 ($first:ident :: $tail:ident).length - 1#64) = false := by bv_arith
          wp_steps
          have hmodel : outputFields ($first:ident :: $tail:ident) = (0, 0, 0, 1) := by
            try simp only [outputFields, decodeHeader, $hp:ident, hs, hone, false_and,
              ↓reduceIte, explicitHeader, hfit, RlpError.code]
          str_finish $m $entry $valid $first using hmodel
    · have hbr : (184#64).ule (BitVec.zeroExtend 64 ($first:ident).toBitVec) = true := by bv_arith
      try simp only [hbr, ↓reduceIte]
      wp_steps
      by_cases hl : 192 ≤ ($first:ident).toNat ∧ ($first:ident).toNat ≤ 247
      · have hlist :
            (200#32).ule (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ($first:ident).toBitVec + 8#32) &&& 255#64)) = true := by
          bv_bits
        try simp only [hlist, ↓reduceIte]
        wp_steps
        have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ($first:ident).toBitVec + 64#32) &&& 255#64 =
            BitVec.ofNat 64 (($first:ident).toNat - 192) := by bv_bits
        have hsize8 : BitVec.zeroExtend 64 (($first:ident).toBitVec + 64#8) =
            BitVec.ofNat 64 (($first:ident).toNat - 192) := by bv_bits
        try simp only [hsize, hsize8]
        by_cases hfit : 1 + (($first:ident).toNat - 192) ≤ ($first:ident :: $tail:ident).length
        · have hcmp : (BitVec.ofNat 64 (($first:ident).toNat - 192)).ule
              (BitVec.ofNat 64 ($first:ident :: $tail:ident).length - 1#64) = true := by bv_arith
          wp_steps
          have hmodel : outputFields ($first:ident :: $tail:ident) = (1, ($first:ident).toNat - 192, 1, 0) := by
            try simp only [outputFields, decodeHeader, $hp:ident, hs, hl, and_self, ↓reduceIte, explicitHeader, hfit]
          str_finish $m $entry $valid $first using hmodel
        · have hcmp : (BitVec.ofNat 64 (($first:ident).toNat - 192)).ule
              (BitVec.ofNat 64 ($first:ident :: $tail:ident).length - 1#64) = false := by bv_arith
          wp_steps
          have hmodel : outputFields ($first:ident :: $tail:ident) = (0, 0, 0, 1) := by
            try simp only [outputFields, decodeHeader, $hp:ident, hs, hl, and_self, ↓reduceIte, explicitHeader, hfit, RlpError.code]
          str_finish $m $entry $valid $first using hmodel
      · have hlist :
            (200#32).ule (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ($first:ident).toBitVec + 8#32) &&& 255#64)) = false := by
          bv_bits
        try simp only [hlist, Bool.false_eq_true, ↓reduceIte]
        wp_steps
        let width := ($first:ident).toNat - (if 248 ≤ ($first:ident).toNat then 247 else 183)
        have hw : 1 ≤ width ∧ width ≤ 8 := by
          dsimp [width]
          split <;> omega
        have hsize :
            BitVec.zeroExtend 64
                (BitVec.zeroExtend 32 ($first:ident).toBitVec -
                  if (247#64).ult (BitVec.zeroExtend 64 ($first:ident).toBitVec) = true then 4294967287#32
                  else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 width := by
          dsimp [width]
          by_cases hflag : 248 ≤ ($first:ident).toNat
          · have ht : (247#64).ult (BitVec.zeroExtend 64 ($first:ident).toBitVec) = true := by bv_arith
            try simp only [ht, hflag, ↓reduceIte]
            bv_bits
          · have ht : (247#64).ult (BitVec.zeroExtend 64 ($first:ident).toBitVec) = false := by bv_arith
            try simp only [ht, hflag, Bool.false_eq_true, ↓reduceIte]
            bv_bits
        try simp only [hsize]
        by_cases htrunc : ($tail:ident).length < width
        · have hcmp : (BitVec.ofNat 64 ($first:ident :: $tail:ident).length - 1#64).ult
              (BitVec.ofNat 64 width) = true := by
            have hlen : ($first:ident :: $tail:ident).length = ($tail:ident).length + 1 := rfl
            bv_arith
          wp_steps
          have ht : (($tail:ident).take width).length < width := by simp only [List.length_take]; omega
          dsimp only [width] at ht
          have hmodel : outputFields ($first:ident :: $tail:ident) = (0, 0, 0, 1) := by
            try simp only [outputFields, decodeHeader, $hp:ident, hs, hl, ↓reduceIte, ht, RlpError.code]
          str_finish $m $entry $valid $first using hmodel
        · have hfield : width ≤ ($tail:ident).length := by omega
          have hcmp : (BitVec.ofNat 64 ($first:ident :: $tail:ident).length - 1#64).ult
              (BitVec.ofNat 64 width) = false := by
            have hlen : ($first:ident :: $tail:ident).length = ($tail:ident).length + 1 := rfl
            bv_arith
          have ht : ¬(($tail:ident).take width).length < width := by simp only [List.length_take]; omega
          cases $tail:ident with
          | nil => simp only [List.length_nil] at hfield; omega
          | cons d0 rest =>
            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
            wp_steps
            by_cases hz : d0 = 0
            · subst d0
              wp_steps
              have hhead : ((0 :: rest : List UInt8).take width).head? = some 0 := by
                rw [List.take_cons (by omega)]
                rfl
              dsimp only [width] at ht hhead
              have hmodel : outputFields ($first:ident :: 0 :: rest) = (0, 0, 0, 3) := by
                try simp only [outputFields, decodeHeader, $hp:ident, hs, hl, ↓reduceIte, ht, hhead, RlpError.code]
              str_finish $m $entry $valid $first using hmodel
            · have hnz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
                intro hzero
                apply hz
                apply UInt8.eq_iff_toBitVec_eq.mpr
                change d0.toBitVec = 0#8
                bv_arith
              wp_steps
              have hhead : ((d0 :: rest).take width).head? ≠ some 0 := by
                rw [List.take_cons (by omega)]
                exact fun he => hz (Option.some.inj he)
              have hflagOut :
                  (if (BitVec.ofNat 64 ($first:ident).toNat).ule 247#64 = true then 0#64 else 1#64) =
                    BitVec.ofNat 64 (if 248 ≤ ($first:ident).toNat then 1 else 0) := by
                by_cases hflag : 248 ≤ ($first:ident).toNat
                · have hf : (BitVec.ofNat 64 ($first:ident).toNat).ule 247#64 = false := by bv_arith
                  try simp only [hf, hflag, Bool.false_eq_true, ↓reduceIte]
                · have hf : (BitVec.ofNat 64 ($first:ident).toNat).ule 247#64 = true := by bv_arith
                  try simp only [hf, hflag, ↓reduceIte]
              by_cases hw1 : width = 1
              · simp only [hw1]
                wp_steps
                try simp only [byte_zext, hflagOut]
                have hbound : d0.toNat < 2 ^ 64 := by
                  have hu0 : d0.toNat < 256 := d0.toBitVec.isLt
                  omega
                have hmodel := long_fields $first:ident (d0 :: rest) width d0.toNat
                  (by omega) hl rfl hfield hhead
                  (by rw [hw1]; simp [bigEndian]) hbound
                try simp only [hw1] at hmodel
                by_cases hsmall : d0.toNat ≤ 55
                · have hcmpSmall : (56#64).ule (BitVec.ofNat 64 d0.toNat) = false := by bv_arith
                  wp_steps
                  try simp only [hsmall, ↓reduceIte] at hmodel
                  str_finish $m $entry $valid $first using hmodel
                · have hcmpSmall : (56#64).ule (BitVec.ofNat 64 d0.toNat) = true := by bv_arith
                  by_cases hfit : 1 + 1 + d0.toNat ≤ ($first:ident :: d0 :: rest).length
                  · have hcmpFit : (BitVec.ofNat 64 d0.toNat).ule
                        (BitVec.ofNat 64 ($first:ident :: d0 :: rest).length - 2#64) = true := by bv_arith
                    wp_steps
                    try simp only [hsmall, hfit, ↓reduceIte] at hmodel
                    str_finish $m $entry $valid $first using hmodel
                  · have hcmpFit : (BitVec.ofNat 64 d0.toNat).ule
                        (BitVec.ofNat 64 ($first:ident :: d0 :: rest).length - 2#64) = false := by bv_arith
                    wp_steps
                    try simp only [hsmall, hfit, ↓reduceIte] at hmodel
                    str_finish $m $entry $valid $first using hmodel
              · by_cases hw2 : width = 2
                · cases rest with
                  | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                  | cons d1 rest =>
                    wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                    try simp only [hw2]
                    wp_steps
                    try simp only [pair_length]
                    try simp only [byte_zext, hflagOut]
                    let payload := 256 * d0.toNat + d1.toNat
                    have hbound : payload < 2 ^ 64 := by
                      have hu0 : d0.toNat < 256 := d0.toBitVec.isLt
                      have hu1 : d1.toNat < 256 := d1.toBitVec.isLt
                      dsimp [payload]; omega
                    have hmodel := long_fields $first:ident (d0 :: d1 :: rest) width payload
                      (by omega) hl rfl hfield hhead
                      (by rw [hw2]; simp [bigEndian, payload]) hbound
                    try simp only [hw2] at hmodel
                    have hlarge : ¬payload ≤ 55 := by
                      have hnonzero : d0.toNat ≠ 0 := by
                        intro hz0
                        apply hz
                        apply UInt8.eq_iff_toBitVec_eq.mpr
                        apply BitVec.eq_of_toNat_eq
                        exact hz0
                      dsimp [payload]; omega
                    have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                    by_cases hfit : 1 + 2 + payload ≤ ($first:ident :: d0 :: d1 :: rest).length
                    · have hcmpFit : (BitVec.ofNat 64 payload).ule
                          (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: rest).length - 3#64) = true := by bv_arith
                      wp_steps
                      try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                      str_finish $m $entry $valid $first using hmodel
                    · have hcmpFit : (BitVec.ofNat 64 payload).ule
                          (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: rest).length - 3#64) = false := by bv_arith
                      wp_steps
                      try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                      str_finish $m $entry $valid $first using hmodel
                · wp_steps
                  have hbad :
                      (BitVec.zeroExtend 32 ($first:ident).toBitVec ==
                        if (247#64).ult (BitVec.zeroExtend 64 ($first:ident).toBitVec) = true then 247#32 else 183#32) =
                          false := by bv_bits
                  try simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                  wp_steps 1
                  have hcases : width = 3 ∨ width = 4 ∨ width = 5 ∨ width = 6 ∨ width = 7 ∨ width = 8 := by omega
                  rcases hcases with hwid | hwid | hwid | hwid | hwid | hwid
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        try simp only [hwid]
                        wp_steps
                        try simp only [byte_zext, hflagOut]
                        try simp only [BitVec.or_zero, fold_byte_nat]
                        let payload := 256 * (256 * d0.toNat + d1.toNat) + d2.toNat
                        have hbound : payload < 2 ^ 64 := by
                          have hbnd := bigEndian_fits [d0, d1, d2] (by simp)
                          simpa [bigEndian, payload] using hbnd
                        have hmodel := long_fields $first:ident (d0 :: d1 :: d2 :: rest) width payload
                          (by omega) hl rfl hfield hhead
                          (by rw [hwid]; simp [bigEndian, payload]) hbound
                        try simp only [hwid] at hmodel
                        have hlarge : ¬payload ≤ 55 := by
                          have hnonzero : d0.toNat ≠ 0 := by
                            intro hz0
                            apply hz
                            apply UInt8.eq_iff_toBitVec_eq.mpr
                            apply BitVec.eq_of_toNat_eq
                            exact hz0
                          dsimp [payload]; omega
                        have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                        by_cases hfit : 1 + 3 + payload ≤ ($first:ident :: d0 :: d1 :: d2 :: rest).length
                        · have hcmpFit : (BitVec.ofNat 64 payload).ule
                              (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: rest).length - 4#64) = true := by bv_arith
                          wp_steps
                          try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                          str_finish $m $entry $valid $first using hmodel
                        · have hcmpFit : (BitVec.ofNat 64 payload).ule
                              (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: rest).length - 4#64) = false := by bv_arith
                          wp_steps
                          try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                          str_finish $m $entry $valid $first using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          try simp only [hwid]
                          wp_steps
                          try simp only [byte_zext, hflagOut]
                          try simp only [BitVec.or_zero, fold_byte_nat]
                          let payload := 256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat
                          have hbound : payload < 2 ^ 64 := by
                            have hbnd := bigEndian_fits [d0, d1, d2, d3] (by simp)
                            simpa [bigEndian, payload] using hbnd
                          have hmodel := long_fields $first:ident (d0 :: d1 :: d2 :: d3 :: rest) width payload
                            (by omega) hl rfl hfield hhead
                            (by rw [hwid]; simp [bigEndian, payload]) hbound
                          try simp only [hwid] at hmodel
                          have hlarge : ¬payload ≤ 55 := by
                            have hnonzero : d0.toNat ≠ 0 := by
                              intro hz0
                              apply hz
                              apply UInt8.eq_iff_toBitVec_eq.mpr
                              apply BitVec.eq_of_toNat_eq
                              exact hz0
                            dsimp [payload]; omega
                          have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                          by_cases hfit : 1 + 4 + payload ≤ ($first:ident :: d0 :: d1 :: d2 :: d3 :: rest).length
                          · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: rest).length - 5#64) = true := by bv_arith
                            wp_steps
                            try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                            str_finish $m $entry $valid $first using hmodel
                          · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: rest).length - 5#64) = false := by bv_arith
                            wp_steps
                            try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                            str_finish $m $entry $valid $first using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            try simp only [hwid]
                            wp_steps
                            try simp only [byte_zext, hflagOut]
                            try simp only [BitVec.or_zero, fold_byte_nat]
                            let payload := 256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat
                            have hbound : payload < 2 ^ 64 := by
                              have hbnd := bigEndian_fits [d0, d1, d2, d3, d4] (by simp)
                              simpa [bigEndian, payload] using hbnd
                            have hmodel := long_fields $first:ident (d0 :: d1 :: d2 :: d3 :: d4 :: rest) width payload
                              (by omega) hl rfl hfield hhead
                              (by rw [hwid]; simp [bigEndian, payload]) hbound
                            try simp only [hwid] at hmodel
                            have hlarge : ¬payload ≤ 55 := by
                              have hnonzero : d0.toNat ≠ 0 := by
                                intro hz0
                                apply hz
                                apply UInt8.eq_iff_toBitVec_eq.mpr
                                apply BitVec.eq_of_toNat_eq
                                exact hz0
                              dsimp [payload]; omega
                            have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                            by_cases hfit : 1 + 5 + payload ≤ ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length
                            · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                  (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length - 6#64) = true := by bv_arith
                              wp_steps
                              try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                              str_finish $m $entry $valid $first using hmodel
                            · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                  (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: rest).length - 6#64) = false := by bv_arith
                              wp_steps
                              try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                              str_finish $m $entry $valid $first using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                            | cons d5 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                              try simp only [hwid]
                              wp_steps
                              try simp only [byte_zext, hflagOut]
                              try simp only [BitVec.or_zero, fold_byte_nat]
                              let payload := 256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat
                              have hbound : payload < 2 ^ 64 := by
                                have hbnd := bigEndian_fits [d0, d1, d2, d3, d4, d5] (by simp)
                                simpa [bigEndian, payload] using hbnd
                              have hmodel := long_fields $first:ident (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) width payload
                                (by omega) hl rfl hfield hhead
                                (by rw [hwid]; simp [bigEndian, payload]) hbound
                              try simp only [hwid] at hmodel
                              have hlarge : ¬payload ≤ 55 := by
                                have hnonzero : d0.toNat ≠ 0 := by
                                  intro hz0
                                  apply hz
                                  apply UInt8.eq_iff_toBitVec_eq.mpr
                                  apply BitVec.eq_of_toNat_eq
                                  exact hz0
                                dsimp [payload]; omega
                              have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                              by_cases hfit : 1 + 6 + payload ≤ ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length
                              · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                    (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length - 7#64) = true := by bv_arith
                                wp_steps
                                try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                str_finish $m $entry $valid $first using hmodel
                              · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                    (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest).length - 7#64) = false := by bv_arith
                                wp_steps
                                try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                str_finish $m $entry $valid $first using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                            | cons d5 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                              | cons d6 rest =>
                                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                try simp only [hwid]
                                wp_steps
                                try simp only [byte_zext, hflagOut]
                                try simp only [BitVec.or_zero, fold_byte_nat]
                                let payload := 256 * (256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat) + d6.toNat
                                have hbound : payload < 2 ^ 64 := by
                                  have hbnd := bigEndian_fits [d0, d1, d2, d3, d4, d5, d6] (by simp)
                                  simpa [bigEndian, payload] using hbnd
                                have hmodel := long_fields $first:ident (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest) width payload
                                  (by omega) hl rfl hfield hhead
                                  (by rw [hwid]; simp [bigEndian, payload]) hbound
                                try simp only [hwid] at hmodel
                                have hlarge : ¬payload ≤ 55 := by
                                  have hnonzero : d0.toNat ≠ 0 := by
                                    intro hz0
                                    apply hz
                                    apply UInt8.eq_iff_toBitVec_eq.mpr
                                    apply BitVec.eq_of_toNat_eq
                                    exact hz0
                                  dsimp [payload]; omega
                                have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                                by_cases hfit : 1 + 7 + payload ≤ ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length
                                · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                      (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length - 8#64) = true := by bv_arith
                                  wp_steps
                                  try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                  str_finish $m $entry $valid $first using hmodel
                                · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                      (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: rest).length - 8#64) = false := by bv_arith
                                  wp_steps
                                  try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                  str_finish $m $entry $valid $first using hmodel
                  · cases rest with
                    | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                    | cons d1 rest =>
                      wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                      cases rest with
                      | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                      | cons d2 rest =>
                        wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                        cases rest with
                        | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                        | cons d3 rest =>
                          wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                          cases rest with
                          | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                          | cons d4 rest =>
                            wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                            cases rest with
                            | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                            | cons d5 rest =>
                              wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                              cases rest with
                              | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                              | cons d6 rest =>
                                wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                cases rest with
                                | nil => simp only [List.length_cons, List.length_nil] at hfield; omega
                                | cons d7 rest =>
                                  wp_conv_pre => rw [List.map_cons, pointsToBytesRO_cons]
                                  try simp only [hwid]
                                  wp_steps
                                  try simp only [byte_zext, hflagOut]
                                  try simp only [BitVec.or_zero, fold_byte_nat]
                                  let payload := 256 * (256 * (256 * (256 * (256 * (256 * (256 * (d0.toNat) + d1.toNat) + d2.toNat) + d3.toNat) + d4.toNat) + d5.toNat) + d6.toNat) + d7.toNat
                                  have hbound : payload < 2 ^ 64 := by
                                    have hbnd := bigEndian_fits [d0, d1, d2, d3, d4, d5, d6, d7] (by simp)
                                    simpa [bigEndian, payload] using hbnd
                                  have hmodel := long_fields $first:ident (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest) width payload
                                    (by omega) hl rfl hfield hhead
                                    (by rw [hwid]; simp [bigEndian, payload]) hbound
                                  try simp only [hwid] at hmodel
                                  have hlarge : ¬payload ≤ 55 := by
                                    have hnonzero : d0.toNat ≠ 0 := by
                                      intro hz0
                                      apply hz
                                      apply UInt8.eq_iff_toBitVec_eq.mpr
                                      apply BitVec.eq_of_toNat_eq
                                      exact hz0
                                    dsimp [payload]; omega
                                  have hcmpSmall : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
                                  by_cases hfit : 1 + 8 + payload ≤ ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length
                                  · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                        (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length - 9#64) = true := by bv_arith
                                    wp_steps
                                    try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                    str_finish $m $entry $valid $first using hmodel
                                  · have hcmpFit : (BitVec.ofNat 64 payload).ule
                                        (BitVec.ofNat 64 ($first:ident :: d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: d6 :: d7 :: rest).length - 9#64) = false := by bv_arith
                                    wp_steps
                                    try simp only [hlarge, hfit, ↓reduceIte] at hmodel
                                    str_finish $m $entry $valid $first using hmodel


    ))

private theorem str_cons_valid [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hp : ¬ first.toNat < 128)
    (hvalid : (outputFields (first :: tail)).1 = 0 ∧ (outputFields (first :: tail)).2.2.2 = 0) :
    let prog := rlpPC28.rebase rlpPl28.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_str")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeStr (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen0 : initial.length = (fourWords (sliceFields (decodeStr (first :: tail)))).length := by assumption
  have hlen : initial.length = 32 := hlen0.trans (fourWords_length _)
  have hbound : (first :: tail).length < 2^64 := by omega
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢
      memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  have hvalid : (outputFields (first :: tail)).1 = 0 ∧
      (outputFields (first :: tail)).2.2.2 = 0 := ⟨by assumption, by assumption⟩
  wp_cut_codeLoaded
  str_parse a s0 hvalid first tail hp

private theorem str_cons_invalid [RlpPlaced] (first : UInt8) (tail initial : List UInt8)
    (hp : ¬ first.toNat < 128)
    (hvalid : ¬ ((outputFields (first :: tail)).1 = 0 ∧ (outputFields (first :: tail)).2.2.2 = 0)) :
    let prog := rlpPC28.rebase rlpPl28.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_str")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeStr (first :: tail) initial)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen0 : initial.length = (fourWords (sliceFields (decodeStr (first :: tail)))).length := by assumption
  have hlen : initial.length = 32 := hlen0.trans (fourWords_length _)
  have hbound : (first :: tail).length < 2^64 := by omega
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢
      memRegion a.output 32 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre => simp only [scratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  str_parse a s0 hvalid first tail hp

theorem str_cons [RlpPlaced] (first : UInt8) (tail initial : List UInt8) :
    let prog := rlpPC28.rebase rlpPl28.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_str")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (sliceDecodeSpec rlpMpl decodeStr (first :: tail) initial)) := by
  by_cases hp : first.toNat < 128
  · exact str_literal first tail initial hp
  by_cases hvalid : (outputFields (first :: tail)).1 = 0 ∧ (outputFields (first :: tail)).2.2.2 = 0
  · exact str_cons_valid first tail initial hp hvalid
  · exact str_cons_invalid first tail initial hp hvalid

end CaseStudies.AlloyRlp.Proofs
