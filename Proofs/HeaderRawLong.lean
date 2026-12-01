module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawNoAlloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem raw_shortList_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    decodeRawResult (first :: tail) = { error := 1 } := by
  have hn : ¬1 + (first.toNat - 192) ≤ tail.length + 1 := by omega
  simp [decodeRawResult, decodeRaw, decodeHeader, show ¬first.toNat < 128 by omega,
    show ¬first.toNat ≤ 183 by omega, hp, explicitHeader, hn,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]

theorem raw_shortList_truncated [RlpRawPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: tail) initial (decodeRawResult (first :: tail)))) := by
  dsimp only
  rw [raw_shortList_truncated_model first tail hp hf]
  wp_entry
  raw_args (first :: tail)
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hb : (first :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (first.toNat - 192)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  raw_start (first :: tail), { error := 1 }
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { error := 1 }

def rawLongWidth (first : UInt8) : Nat :=
  first.toNat - (if 248 ≤ first.toNat then 247 else 183)

theorem rawLongWidth_bounds (first : UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat) :
    1 ≤ rawLongWidth first ∧ rawLongWidth first ≤ 8 := by
  have hb : first.toNat < 256 := first.toBitVec.isLt
  unfold rawLongWidth
  split <;> omega

theorem raw_long_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < rawLongWidth first) :
    decodeRawResult (first :: tail) = { error := 1 } := by
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : min (rawLongWidth first) tail.length < rawLongWidth first := by
    rw [Nat.min_eq_right (by omega)]
    exact hf
  simp only [rawLongWidth] at hn
  simp [decodeRawResult, decodeRaw, decodeHeader, hs, hs', hl, hn, Except.mapError, Except.bind, Bind.bind,
    DecodeError.code, RlpError.code]

set_option hygiene false in
macro "raw_long_entry " first:ident tail:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hb : ($first :: $tail).length < 2^64 := by
      simp only [List.length_cons] at *; omega
    have hnz : BitVec.ofNat 64 ($first :: $tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat) + 8#32) &&& 255#64)) =
          false := by bv_bits
    have hw := rawLongWidth_bounds $first hp
    have hwidth : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat) -
          (if (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)).ule 247#32 = false
            then 4294967287#32 else 4294967223#32)) &&& 255#64 =
        BitVec.ofNat 64 (rawLongWidth $first) := by
      unfold rawLongWidth; split <;> bv_bits))

theorem raw_long_truncated [RlpRawPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < rawLongWidth first) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: tail) initial (decodeRawResult (first :: tail)))) := by
  dsimp only
  rw [raw_long_truncated_model first tail hp hf]
  wp_entry
  raw_args (first :: tail)
  raw_long_entry first tail
  have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  raw_start (first :: tail), { error := 1 }
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { error := 1 }

theorem raw_long_zero_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : rawLongWidth first ≤ tail.length + 1) :
    decodeRawResult (first :: 0 :: tail) = { error := 3 } := by
  have hw := rawLongWidth_bounds first hp
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : ¬min (rawLongWidth first) (tail.length + 1) < rawLongWidth first := by omega
  have hz : (List.take (rawLongWidth first) (0 :: tail)).head? = some 0 := by
    cases hk : rawLongWidth first with
    | zero => omega
    | succ k => simp
  simp only [rawLongWidth] at hn hz
  simp [decodeRawResult, decodeRaw, decodeHeader, hs, hs', hl, hn, hz, Except.mapError, Except.bind, Bind.bind,
    DecodeError.code, RlpError.code]

theorem raw_long_zero [RlpRawPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : rawLongWidth first ≤ tail.length + 1) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: 0 :: tail) initial (decodeRawResult (first :: 0 :: tail)))) := by
  dsimp only
  rw [raw_long_zero_model first tail hp hf]
  wp_entry
  let rest : List UInt8 := 0 :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  raw_args (first :: rest)
  raw_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (rawLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [List.length_cons, rest] at *; bv_arith
  raw_start (first :: rest), { error := 3 }
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { error := 3 }

end CaseStudies.AlloyRlp.Proofs.Raw
