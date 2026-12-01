module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLongOne

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem heap_be_fold_ge (digits : List UInt8) (acc : Nat) :
    acc ≤ digits.foldl (fun n b => 256 * n + b.toNat) acc := by
  induction digits generalizing acc with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have hs : acc ≤ 256 * acc + b.toNat := by omega
    exact Nat.le_trans hs (ih _)

theorem heap_be_long_large (field : List UInt8) (hw : 2 ≤ field.length)
    (hz : field.head? ≠ some 0) : 56 ≤ bigEndian field := by
  cases field with
  | nil => simp at hw
  | cons d0 rest =>
    have hn : 0 < d0.toNat := by
      have hne : d0.toNat ≠ 0 := by
        intro he
        have hd : d0 = 0 := by
          apply UInt8.eq_iff_toBitVec_eq.mpr
          exact BitVec.eq_of_toNat_eq he
        exact hz (by simp [hd])
      omega
    cases rest with
    | nil => simp at hw
    | cons d1 tail =>
      have hfold := heap_be_fold_ge tail (256 * d0.toNat + d1.toNat)
      simp only [bigEndian, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
      omega

theorem raw_long_field_model (first : UInt8) (field tail : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hv : 56 ≤ bigEndian field)
    (he : first.toNat < 248 ∨ tail.length < bigEndian field) :
    decodeRawResult (first :: (field ++ tail)) =
      if bigEndian field ≤ tail.length then
        { offset := 1 + field.length, length := bigEndian field,
          consumed := 1 + field.length + bigEndian field }
      else { error := 1 } := by
  have hwidth : rawLongWidth first = field.length := by
    unfold rawLongWidth
    split <;> omega
  have hn : ¬first.toNat < 128 := by omega
  have hs : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hbound := bigEndian_fits field hw.2
  have hsize : ¬bigEndian field ≤ 55 := by omega
  have hlength : ¬field.length < field.length := by omega
  have hfull : (1 + field.length + bigEndian field ≤ field.length + tail.length + 1) ↔
      bigEndian field ≤ tail.length := by omega
  have hnotbig : ¬18446744073709551616 ≤ bigEndian field := by omega
  have hwidth' : first.toNat - (if 248 ≤ first.toNat then 247 else 183) =
      field.length := hwidth
  have hh : decodeHeader (first :: (field ++ tail)) =
      if bigEndian field ≤ tail.length then
        .ok (⟨decide (248 ≤ first.toNat), bigEndian field⟩, 1 + field.length)
      else .error .inputTooShort := by
    simp only [decodeHeader, hn, hs, hl, ↓reduceIte, hwidth', List.take_left,
      hlength, hz, hnotbig, hsize, explicitHeader,
      List.length_cons, List.length_append, hfull]
  have hrem : field.length + tail.length + 1 - (1 + field.length) = tail.length := by omega
  by_cases hf : bigEndian field ≤ tail.length
  · have hstring : ¬248 ≤ first.toNat := by omega
    simp [decodeRawResult, decodeRaw, hh, hf, hstring,
      Except.mapError, Except.bind, Bind.bind, DecodeError.code, hrem, Nat.min_eq_left hf]
  · simp [decodeRawResult, decodeRaw, hh, hf,
      Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]

theorem raw_long_two [RlpRawPlaced] (h : HeapContext)
    (first d0 d1 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 185 ∨ first.toNat = 249) (hz : d0 ≠ 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian [d0, d1]) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: d0 :: d1 :: tail) initial (decodeRawResult (first :: d0 :: d1 :: tail)))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1] := by simp only [bigEndian, List.foldl_cons,
    List.foldl_nil, Nat.mul_zero, Nat.zero_add]; omega
  have hm := raw_long_field_model first [d0, d1] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he
  change decodeRawResult (first :: d0 :: d1 :: tail) = _ at hm
  rw [hm]
  by_cases hf : bigEndian [d0, d1] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    wp_entry
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
    have hwidthNat : rawLongWidth first = 2 := by
      rcases hprefix with hp | hp <;> simp [rawLongWidth, hp]
    let rest : List UInt8 := d0 :: d1 :: tail
    have hrestlen : rest.length = tail.length + 2 := by simp [rest]
    raw_args (first :: rest)
    raw_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = 2#64 := by bv_bits
    have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
    have hbound := bigEndian_fits [d0, d1] (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64 - 2#64) = true := by
      simp only [rest, List.length_cons] at *; bv_arith
    have hstring : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ule 247#32 = true := by
      bv_arith
    raw_start (first :: rest), { offset := 3, length := bigEndian [d0, d1], consumed := 3 + bigEndian [d0, d1] }
    simp only [rest, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [pair_length, ← show bigEndian [d0, d1] = 256 * d0.toNat + d1.toNat by
      simp [bigEndian]]
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish { offset := 3, length := bigEndian [d0, d1], consumed := 3 + bigEndian [d0, d1] }
  · simp only [hf, ↓reduceIte]
    wp_entry
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
    have hwidthNat : rawLongWidth first = 2 := by
      rcases hprefix with hp | hp <;> simp [rawLongWidth, hp]
    let rest : List UInt8 := d0 :: d1 :: tail
    have hrestlen : rest.length = tail.length + 2 := by simp [rest]
    raw_args (first :: rest)
    raw_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = 2#64 := by bv_bits
    have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
    have hbound := bigEndian_fits [d0, d1] (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian [d0, d1])).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64 - 2#64) = false := by
      simp only [rest, List.length_cons] at *; bv_arith
    raw_start (first :: rest), { error := 1 }
    simp only [rest, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [pair_length, ← show bigEndian [d0, d1] = 256 * d0.toNat + d1.toNat by
      simp [bigEndian]]
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish { error := 1 }

set_option hygiene false in
macro "raw_long_fields_result " first:ident "," field:term "," tail:ident "," width:term "," result:term : tactic =>
  `(tactic| (
    wp_entry
    have hp : (184 ≤ ($first).toNat ∧ ($first).toNat ≤ 191) ∨ 248 ≤ ($first).toNat := by omega
    have hwidthNat : rawLongWidth $first = $width := by
      rcases hprefix with hp | hp <;> simp [rawLongWidth, hp]
    let rest : List UInt8 := $field ++ $tail
    have hrestlen : rest.length = ($tail).length + $width := by simp [rest]
    raw_args ($first :: rest)
    raw_long_entry $first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ($first).toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
    have hcompare : (BitVec.ofNat 64 (rawLongWidth $first)).ule
        (BitVec.ofNat 64 ($first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, rest, List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
    have hbound := bigEndian_fits $field (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian $field)).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 ($first :: rest).length - BitVec.ofNat 64 (1 + $width)) =
          decide (bigEndian $field ≤ ($tail).length) := by
      simp only [hf, decide_true, decide_false]
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hstring : (BitVec.zeroExtend 64 ($first).toBitVec).ult 248#64 =
        decide (($first).toNat < 248) := by
      by_cases hsflag : ($first).toNat < 248 <;>
        simp only [hsflag, decide_true, decide_false] <;> bv_arith
    raw_start ($first :: rest), $result
    simp only [rest, List.append_cons, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hf hsmall hbody
    simp only [pair_length, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish $result))
theorem raw_long_three [RlpRawPlaced] (h : HeapContext)
    (first d0 d1 d2 : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 186 ∨ first.toNat = 250) (hz : d0 ≠ 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian [d0, d1, d2]) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: ([d0, d1, d2] ++ tail)) initial (decodeRawResult (first :: ([d0, d1, d2] ++ tail))))) := by
  dsimp only
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  rw [raw_long_field_model first [d0, d1, d2] tail (by simp)
    (by simpa using hprefix) (by simpa using hz) hv he]
  by_cases hf : bigEndian [d0, d1, d2] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : first.toNat < 248 := by omega
    raw_long_fields_result first, [d0, d1, d2], tail, 3, { offset := 4, length := bigEndian [d0, d1, d2], consumed := 4 + bigEndian [d0, d1, d2] }
  · simp only [hf, ↓reduceIte]
    raw_long_fields_result first, [d0, d1, d2], tail, 3, { error := 1 }
end CaseStudies.AlloyRlp.Proofs.Raw
