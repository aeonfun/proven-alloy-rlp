module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendEntry
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option maxRecDepth 100000
attribute [local wp_norm] pair_length fold_byte fold_byte_nat BitVec.or_zero

set_option hygiene false in
macro "append_long_entry_reset" : tactic =>
  `(tactic| run_tac do
    let ref ← getOrCreateWpNormSimpCacheRef
    ref.set none
    wpNormBaseSimpCacheRef.set none)

set_option hygiene false in
macro "append_long_list_enter " field:term "," width:num : tactic => do
  let n := width.getNat
  let count := if n == 1 then 49 else if n == 2 then 51 else 53 + 4 * n
  let steps := Lean.Syntax.mkNumLit (toString count)
  `(tactic| (
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by
      right
      try simp only [List.length_cons, List.length_nil] at hprefix
      omega
    let rest : List UInt8 := $field ++ (payload ++ suffix)
    have hrestlen : rest.length = $width + payload.length + suffix.length := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil]
      omega
    append_long_facts
    have hmaskNat : BitVec.ofNat 64 first.toNat &&& 255#64 =
        BitVec.ofNat 64 first.toNat := by bv_arith
    have hwidthNat : appendLongWidth first = $width := by
      try simp only [List.length_cons, List.length_nil] at hprefix
      unfold appendLongWidth; split <;> omega
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by
      try simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    have hcompare : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
        (BitVec.ofNat 64 $width) = false := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *; bv_arith
    try
      have hnotTwo : $width ≠ 2 := by decide
      have hd0asNat : BitVec.zeroExtend 64 d0.toBitVec = BitVec.ofNat 64 d0.toNat := byte_zext d0
    have hd0asNat32 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 d0.toNat)) = BitVec.ofNat 64 d0.toNat := by
      have hbb : d0.toNat < 256 := d0.toBitVec.isLt
      bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hn : d0 ≠ 0 := by simpa using hzero
      have hnn : d0.toNat ≠ 0 := fun he => hn (UInt8.toNat_inj.mp he)
      bv_arith
    have hpayloadBound : payload.length < 2^64 := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at hb; omega
    have hsmall : (56#64).ule (BitVec.ofNat 64 (bigEndian $field)) = true := by
      rw [← hsize]; bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width)) = true := by
      rw [← hsize]
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *; bv_arith
    have hlist : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by
      try simp only [List.length_cons, List.length_nil] at hprefix
      bv_arith
    have hnotBase : (BitVec.zeroExtend 32 first.toBitVec == 247#32) = false := by
      try simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    have hlistBit : ((if (BitVec.zeroExtend 64 first.toBitVec).ule 247#64 = true then
        0#64 else 1#64).getLsbD 0 == false) = false := by
      try simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    try simp only [hlist, ↓reduceIte] at hwidthExec hwidthActual
    try
      have hword32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (bigEndian $field))) =
          BitVec.ofNat 64 (bigEndian $field) := by
        have hbb := bigEndian_lt_pow $field
        simp only [List.length_cons, List.length_nil] at hbb
        bv_arith
    have hcursor : p + 1#64 + BitVec.ofNat 64 $width + BitVec.ofNat 64 payload.length =
        p + BitVec.ofNat 64 (1 + $width + payload.length) := by bv_arith
    have hptr : p + 1#64 + BitVec.ofNat 64 $width = p + BitVec.ofNat 64 (1 + $width) := by bv_arith
    have hrem : BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width) -
        BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil]; bv_arith
    have hpayloadNz : BitVec.ofNat 64 payload.length ≠ 0#64 := by bv_arith
    have hwireSize := hsize.symm
    clear hsize
    try simp only [hwireSize] at hword32
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
      at hwireSize hsmall hbody
    simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
    simp only [rest, List.cons_append, List.nil_append] at *
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    wp_conv_pre => rw [memRegion_split_sub s0.sp 112 8 104,
      memRegion_split_sub s0.sp 104 8 96,
      memRegion_split_sub s0.sp 96 8 88,
      memRegion_split_sub s0.sp 88 24 64,
      memRegion_split_sub s0.sp 64 8 56,
      memRegion_split_sub s0.sp 56 8 48,
      memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
    wp_conv_pre => rw [memRegion_eight (s0.sp - 104#64), memRegion_eight (s0.sp - 96#64),
      memRegion_eight (s0.sp - 64#64), memRegion_eight (s0.sp - 56#64),
      memRegion_eight (s0.sp - 48#64), memRegion_eight (s0.sp - 32#64),
      memRegion_eight (s0.sp - 24#64), memRegion_eight (s0.sp - 16#64),
      memRegion_eight (s0.sp - 8#64)]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)
    unfold appendCoreSaved MallocngProcPreserved
    iterate $steps:num (append_long_entry_reset; wp_step)
    append_long_entry_reset
    wp_done))


end CaseStudies.AlloyRlp.Proofs
