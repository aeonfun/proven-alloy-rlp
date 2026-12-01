module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongHeader
public import CaseStudies.AlloyRlp.Proofs.Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false
set_option maxRecDepth 100000

set_option hygiene false in
macro "append_long_field_error " field:term "," width:num : tactic =>
  `(tactic| (
    dsimp only
    by_cases hf : bigEndian $field ≤ tail.length
    all_goals try (exfalso; omega)
    all_goals
      simp only [hf, ↓reduceIte]
      wp_entry
      have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
      let rest : List UInt8 := $field ++ tail
      have hrestlen : rest.length = tail.length + $width := by simp [rest]
      append_long_facts
      have hmaskNat : BitVec.ofNat 64 first.toNat &&& 255#64 =
          BitVec.ofNat 64 first.toNat := by bv_arith
      have hwidthNat : appendLongWidth first = $width := by
        unfold appendLongWidth; split <;> omega
      have hwidthExec : BitVec.zeroExtend 64
          (BitVec.zeroExtend 32 first.toBitVec -
            if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
              4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
      have hcompare : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
          (BitVec.ofNat 64 $width) = false := by
        simp only [rest, List.length_cons, List.length_nil, List.length_append] at *; bv_arith
      have hd0 : 0 < d0.toNat := by
        have hn : d0.toNat ≠ 0 := by
          intro heq
          apply hz
          apply UInt8.eq_iff_toBitVec_eq.mpr
          exact BitVec.eq_of_toNat_eq heq
        omega
      have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
      try
        have hlongWidth : 3 ≤ $width := by decide
        have hd0asNat : BitVec.zeroExtend 64 d0.toBitVec = BitVec.ofNat 64 d0.toNat :=
          byte_zext d0
      have hd0asNat32 : BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.ofNat 64 d0.toNat)) = BitVec.ofNat 64 d0.toNat := by
        have hd0bound : d0.toNat < 256 := d0.toBitVec.isLt
        bv_arith
      have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
      have hbound := bigEndian_fits $field (by simp)
      have hlarge : 56 ≤ bigEndian $field := by
        simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
        omega
      have hsmall : (56#64).ule (BitVec.ofNat 64 (bigEndian $field)) = true := by bv_arith
      have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
          (BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width)) =
            decide (bigEndian $field ≤ tail.length) := by
        simp only [hf, decide_true, decide_false]
        simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
        bv_arith
      try simp only [hf, decide_true, decide_false] at hbody
      have hisList : (if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          1#32 else 0#32).getLsbD 0 = decide (248 ≤ first.toNat) := by
        by_cases hl : 248 ≤ first.toNat
        all_goals simp only [hl, decide_true, decide_false]; bv_bits
      have hnotBase : (BitVec.zeroExtend 32 first.toBitVec ==
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then 247#32 else 183#32) =
          false := by bv_bits
      have hnotList : bigEndian $field ≤ tail.length → first.toNat < 248 := by intro _; omega
      try have hstring : first.toNat < 248 := by omega
      try have hstringFlag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = false := by bv_arith
      try simp only [hstringFlag, Bool.false_eq_true, ↓reduceIte] at hwidthExec hwidthActual hnotBase
      try
        have hstringTest : ((if (BitVec.zeroExtend 64 first.toBitVec).ule 247#64 = true then
            0#64 else 1#64).getLsbD 0 == false) = true := by bv_bits
      simp only [rest, List.cons_append, List.nil_append] at hcompare hbody
      simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, List.cons_append,
        List.nil_append]
      append_header_memory
      repeat' (
        run_tac do
          let ref ← getOrCreateWpNormSimpCacheRef
          ref.set none
          wpNormBaseSimpCacheRef.set none
        wp_step)
      simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hf hsmall hbody
      try simp only [wp_norm]
      try simp only [pair_length]
      try simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
      repeat' (
        run_tac do
          let ref ← getOrCreateWpNormSimpCacheRef
          ref.set none
          wpNormBaseSimpCacheRef.set none
        wp_step)
      try
        have hword32 : BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 (bigEndian $field))) =
            BitVec.ofNat 64 (bigEndian $field) := by
          have hb32 := bigEndian_lt_pow $field
          simp only [List.length_cons, List.length_nil] at hb32
          bv_arith
      try simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hword32
      repeat' (
        run_tac do
          let ref ← getOrCreateWpNormSimpCacheRef
          ref.set none
          wpNormBaseSimpCacheRef.set none
        wp_step)
      append_header_finish))



end CaseStudies.AlloyRlp.Proofs
