module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLong

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem raw_long_small_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    decodeRawResult (first :: second :: tail) = { error := 4 } := by
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hle : second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  rcases hp with hp | hp <;>
    simp [decodeRawResult, decodeRaw, decodeBytesList,
      decodeBytes, decodeHeader, hp, hne, hle, hlt, bigEndian,
      Except.mapError, Except.bind, Bind.bind,   DecodeError.code, RlpError.code]

theorem raw_long_small [RlpRawPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: second :: tail) initial (decodeRawResult (first :: second :: tail)))) := by
  dsimp only
  rw [raw_long_small_model first second tail hprefix hs]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : rawLongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [rawLongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  raw_args (first :: rest)
  raw_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = true := by bv_arith
  raw_start (first :: rest), { error := 4 }
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { error := 4 }

theorem raw_long_one_truncated_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat) :
    decodeRawResult (first :: second :: tail) = { error := 1 } := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hsmall : ¬second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  have hbody : ¬2 + second.toNat ≤ tail.length + 1 + 1 := by omega
  rcases hp with hp | hp <;>
    simp [decodeRawResult, decodeRaw, decodeBytesList,
      decodeBytes, decodeHeader, explicitHeader, hp, hne, hsmall, hlt, hbody, bigEndian,
      Except.mapError, Except.bind, Bind.bind,   DecodeError.code, RlpError.code]

theorem raw_long_one_truncated [RlpRawPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: second :: tail) initial (decodeRawResult (first :: second :: tail)))) := by
  dsimp only
  rw [raw_long_one_truncated_model first second tail hprefix hs hf]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : rawLongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [rawLongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  raw_args (first :: rest)
  raw_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  raw_start (first :: rest), { error := 1 }
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { error := 1 }

theorem raw_long_one_string_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length) :
    decodeRawResult (first :: second :: tail) = { offset := 2, length := second.toNat, consumed := 2 + second.toNat } := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hsmall : ¬second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  have hbody : 2 + second.toNat ≤ tail.length + 1 + 1 := by omega
  simp [decodeRawResult, decodeRaw, decodeHeader, explicitHeader, hp, hne, hsmall, hlt, hbody, bigEndian,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code, Nat.min_eq_left hf]

theorem raw_long_one_string [RlpRawPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: second :: tail) initial (decodeRawResult (first :: second :: tail)))) := by
  dsimp only
  rw [raw_long_one_string_model first second tail hprefix hs hf]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : rawLongWidth first = 1 := by simp [rawLongWidth, hprefix]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  raw_args (first :: rest)
  raw_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = true := by
    simp only [rest, List.length_cons] at *; bv_arith
  raw_start (first :: rest), { offset := 2, length := second.toNat, consumed := 2 + second.toNat }
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { offset := 2, length := second.toNat, consumed := 2 + second.toNat }

end CaseStudies.AlloyRlp.Proofs.Raw
