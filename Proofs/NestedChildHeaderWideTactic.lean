module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderFail
public import CaseStudies.AlloyRlp.Proofs.NestedChildLongOne

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

set_option hygiene false in
macro "nested_child_long_fields_error " first:ident "," field:term "," tail:ident "," width:term "," code:term : tactic =>
  `(tactic| (
    apply pure_nestedChild_header_fail_complete s0 ($first :: ($field ++ $tail)) p out slice (BitVec.ofNat 64 $code) hsp
    have hp : (184 ≤ ($first).toNat ∧ ($first).toNat ≤ 191) ∨ 248 ≤ ($first).toNat := by omega
    have hwidthNat : heapLongWidth $first = $width := by
      rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
    let rest : List UInt8 := $field ++ $tail
    have hrestlen : rest.length = ($tail).length + $width := by simp [rest]
    heap_long_entry $first rest
    have hlistExec : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ($first).toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ($first).toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
    have hcompare : (BitVec.ofNat 64 (heapLongWidth $first)).ule
        (BitVec.ofNat 64 ($first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, rest, List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hnonzeroWidthExec : (BitVec.zeroExtend 32 ($first).toBitVec ==
        if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true then 247#32 else 183#32) = false := by bv_bits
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
    have hlargeExec : (56#64).ule (BitVec.ofNat 64 (bigEndian $field)) = true := by bv_arith
    have hbodyExec : (BitVec.ofNat 64 ($first :: rest).length - BitVec.ofNat 64 (1 + $width)).ult
        (BitVec.ofNat 64 (bigEndian $field)) = decide (¬ bigEndian $field ≤ ($tail).length) := by
      simp only [hf, decide_true, decide_false, not_true_eq_false, not_false_eq_true]
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hstring32 : (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)).ult 248#32 =
        decide (($first).toNat < 248) := by
      by_cases hsflag : ($first).toNat < 248 <;>
        simp only [hsflag, decide_true, decide_false] <;> bv_arith
    have hcompareExec : (BitVec.ofNat 64 ($first :: ($field ++ $tail)).length - 1#64).ult
        (BitVec.ofNat 64 $width) = false := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
    simp only [Reg.x0, Reg.x1] at hx0 hx1
    simp only [rest, List.cons_append, List.append_cons, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    simp only [rest, List.cons_append, List.nil_append] at *
    wp_steps
    repeat' nested_child_step_before_target
    try simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hf hsmall hbody hlargeExec hbodyExec
    try wp_norm_state
    try rw [← byte_zext d0]
    try simp only [pair_length]
    try simp only [pair_length, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_steps
    repeat' first
      | nested_child_step_before_target
      | (simp only [pair_length, byte_zext, BitVec.or_zero, fold_byte_nat])
    wp_conv_post =>
      rw [memRegion_split (s0.sp - 128#64) 8 72 (by decide),
        memRegion_split (s0.sp - 128#64 + 8#64) 8 64 (by decide),
        memRegion_split (s0.sp - 128#64 + 8#64 + 8#64) 8 56 (by decide),
        memRegion_split slice 8 8 (by decide)]
    apply SepWP.done
    · wp_focus_close (first | wp_norm_lhs | wp_norm_goal)
    · wp_focus_close wp_norm_lhs
    · wp_unfold_specs
      repeat' (apply And.intro)
      all_goals first | (wp_focus_close (first | wp_norm_lhs | wp_norm_goal)) | sep_entail))
end CaseStudies.AlloyRlp.Proofs
