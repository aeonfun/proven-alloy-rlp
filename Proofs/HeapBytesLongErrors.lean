module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesErrors
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapPurePC9_pairStep_0x1fc [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl9.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 508#64) (hrun : s.status = .Running)
    (hnext : SepWP (heapPurePC9.rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5)
        (heapPl9.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec")).setPC
          (b + 516#64)) P post oom) :
    SepWP (heapPurePC9.rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 508
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" }
  have ht : heapLib9.text.target heapPl9 r =
      heapPl9.ρ "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_bytes_vec" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib9, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable9.text rfl rfl
    (by decide) (show heapLib9.text.relocAt? 508 = some r by decide)
    (show (heapLib9.text.wordAt 508).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl9.base)
      heap9_code_eq heap9_tree_size heapPlaceable9 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl9.base)
      heap9_code_eq heap9_tree_size heapPlaceable9 (by decide)
  · simpa only [ht] using hnext

theorem heapBytes_long_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first) :
    decodeBytesResult (first :: tail) = { error := 1 } := by
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : min (heapLongWidth first) tail.length < heapLongWidth first := by
    rw [Nat.min_eq_right (by omega)]
    exact hf
  simp only [heapLongWidth] at hn
  simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
    decodeBytes, decodeHeader, hs, hs', hl, hn, Except.mapError, Except.bind, Bind.bind,
    heapByteResult, DecodeError.code, RlpError.code]

theorem heapBytes_long_truncated [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeBytesResult (first :: tail)))) := by
  dsimp only
  rw [heapBytes_long_truncated_model first tail hp hf]
  wp_entry
  heap_long_entry first tail
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  heap_bytes_error_start (first :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 1

theorem heapBytes_long_zero_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1) :
    decodeBytesResult (first :: 0 :: tail) = { error := 3 } := by
  have hw := heapLongWidth_bounds first hp
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : ¬min (heapLongWidth first) (tail.length + 1) < heapLongWidth first := by omega
  have hz : (List.take (heapLongWidth first) (0 :: tail)).head? = some 0 := by
    cases hk : heapLongWidth first with
    | zero => omega
    | succ k => simp
  simp only [heapLongWidth] at hn hz
  simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
    decodeBytes, decodeHeader, hs, hs', hl, hn, hz, Except.mapError, Except.bind, Bind.bind,
    heapByteResult, DecodeError.code, RlpError.code]

theorem heapBytes_long_zero [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: tail)) (first :: 0 :: tail) initial 1
          (decodeBytesResult (first :: 0 :: tail)))) := by
  dsimp only
  rw [heapBytes_long_zero_model first tail hp hf]
  wp_entry
  let rest : List UInt8 := 0 :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [List.length_cons, rest] at *; bv_arith
  heap_bytes_error_start (first :: rest), 3
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 3


theorem heapBytes_long_small_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    decodeBytesResult (first :: second :: tail) = { error := 4 } := by
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hle : second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  rcases hp with hp | hp <;>
    simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
      decodeBytes, decodeHeader, hp, hne, hle, hlt, bigEndian,
      Except.mapError, Except.bind, Bind.bind, heapByteResult,
      DecodeError.code, RlpError.code]

theorem heapBytes_long_small [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 0 < second.toNat ∧ second.toNat < 56) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: second :: tail))
          (first :: second :: tail) initial 1 (decodeBytesResult (first :: second :: tail)))) := by
  dsimp only
  rw [heapBytes_long_small_model first second tail hprefix hs]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heapLongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = true := by bv_arith
  heap_bytes_error_start (first :: rest), 4
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 4

theorem heapBytes_long_one_truncated_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat) :
    decodeBytesResult (first :: second :: tail) = { error := 1 } := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hsmall : ¬second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  have hbody : ¬2 + second.toNat ≤ tail.length + 1 + 1 := by omega
  rcases hp with hp | hp <;>
    simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
      decodeBytes, decodeHeader, explicitHeader, hp, hne, hsmall, hlt, hbody, bigEndian,
      Except.mapError, Except.bind, Bind.bind, heapByteResult,
      DecodeError.code, RlpError.code]

theorem heapBytes_long_one_truncated [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: second :: tail))
          (first :: second :: tail) initial 1 (decodeBytesResult (first :: second :: tail)))) := by
  dsimp only
  rw [heapBytes_long_one_truncated_model first second tail hprefix hs hf]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heapLongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  heap_bytes_error_start (first :: rest), 1
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 1

theorem heapBytes_long_one_list_model (first second : UInt8) (tail : List UInt8)
    (hp : first.toNat = 248) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length) :
    decodeBytesResult (first :: second :: tail) = { error := 9 } := by
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hne : second ≠ 0 := by intro he; subst second; simp at hs
  have hsmall : ¬second.toNat ≤ 55 := by omega
  have hlt : ¬18446744073709551616 ≤ second.toNat := by omega
  have hbody : 2 + second.toNat ≤ tail.length + 1 + 1 := by omega
  simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
    decodeBytes, decodeHeader, explicitHeader, hp, hne, hsmall, hlt, hbody, bigEndian,
    Except.mapError, Except.bind, Bind.bind, heapByteResult, DecodeError.code]

theorem heapBytes_long_one_list [RlpHeapPlaced] (h : HeapContext)
    (first second : UInt8) (tail initial : List UInt8)
    (hprefix : first.toNat = 248) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: second :: tail))
          (first :: second :: tail) initial 1 (decodeBytesResult (first :: second :: tail)))) := by
  dsimp only
  rw [heapBytes_long_one_list_model first second tail hprefix hs hf]
  wp_entry
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heapLongWidth first = 1 := by simp [heapLongWidth, hprefix]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, List.length_cons, rest] at *; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = true := by
    simp only [rest, List.length_cons] at *; bv_arith
  heap_bytes_error_start (first :: rest), 9
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 9


end CaseStudies.AlloyRlp.Proofs
