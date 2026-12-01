module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendShortEntry
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact canonical long-header entry to the real decode_append loop. -/
def TierCU64AppendLongEntry [RlpTierCHeapPlaced] (s0 : State) (first : UInt8)
    (field payload suffix : List UInt8) (cursor p vec : BitVec 64) : Prop :=
  SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 340#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 payload.length ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          ((s0.sp - 104#64) ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length))) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗
          memRegion (s0.sp - 112#64) 8 ∗ memRegion (s0.sp - 88#64) 24 ∗
          tierCU64AppendSaved (s0.sp - 112#64) s0))

set_option hygiene false in
macro "tierc_u64_append_long_enter " field:term "," width:term : tactic =>
  `(tactic| (
    have hu : first.toNat < 256 := first.toBitVec.isLt
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hn : d0.toNat ≠ 0 := by
        intro he
        apply hz
        apply UInt8.eq_iff_toBitVec_eq.mpr
        exact BitVec.eq_of_toNat_eq he
      bv_arith
    have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
    have hnz : BitVec.ofNat 64 (first :: ($field ++ (payload ++ suffix))).length ≠ 0#64 := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
        BitVec.ofNat 64 first.toNat := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) = false := by bv_bits
    have hflag : (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
    have hwidthPlain : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec - 4294967287#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
    have hcompare : (BitVec.ofNat 64 ($width : Nat)).ule
        (BitVec.ofNat 64 (first :: ($field ++ (payload ++ suffix))).length - 1#64) = true := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hbelow : (BitVec.ofNat 64 (first :: ($field ++ (payload ++ suffix))).length - 1#64).ult
        (BitVec.ofNat 64 ($width : Nat)) = false := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hbound := bigEndian_fits $field (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian $field)).ule 55#64 = false := by bv_arith
    have hlargeB : (BitVec.ofNat 64 (bigEndian $field)).ult 56#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 (first :: ($field ++ (payload ++ suffix))).length - BitVec.ofNat 64 (1 + $width)) = true := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hbodyBelow : (BitVec.ofNat 64 (first :: ($field ++ (payload ++ suffix))).length -
        BitVec.ofNat 64 (1 + $width)).ult (BitVec.ofNat 64 (bigEndian $field)) = false := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    have hstring : (BitVec.zeroExtend 64 first.toBitVec).ult 248#64 = false := by bv_arith
    have hrem : BitVec.ofNat 64 (first :: ($field ++ (payload ++ suffix))).length -
        BitVec.ofNat 64 (1 + $width) - BitVec.ofNat 64 (bigEndian $field) = BitVec.ofNat 64 suffix.length := by
      simp only [List.length_cons, List.length_nil, List.length_append] at *; bv_arith
    simp only [List.cons_append, List.nil_append] at *
    have hflag32 : (247#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
    have hlargeExec : (56#64).ule (BitVec.ofNat 64 payload.length) = true := by bv_arith
    have hnonempty : BitVec.ofNat 64 payload.length ≠ 0#64 := by bv_arith
    have hnext : p + 1#64 + BitVec.ofNat 64 $width + BitVec.ofNat 64 payload.length =
        p + BitVec.ofNat 64 (1 + $width + payload.length) := by bv_arith
    simp only [List.length_cons, List.length_nil, List.length_append, Nat.reduceAdd] at *
    have hwireSize := hsize.symm
    clear hsize
    unfold TierCU64AppendLongEntry inputBytes tierCU64AppendSaved MallocngProcPreserved
    simp only [Reg.x1, Reg.x2] at hx1 hx2
    simp only [List.length_cons, List.length_nil, List.length_append, Nat.reduceAdd, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    repeat' (first | wp_done | wp_step)
    all_goals
      simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hwireSize hsmall hlargeB hbody hbodyBelow hrem
      try simp only [pair_length, byte_zext, nestedVec_pair_length_nat, BitVec.or_zero, fold_byte_nat]
      try simp only [hwidthPlain, hwireSize]
      simp only [hwireSize] at hsmall hlargeB hbody hbodyBelow hrem
      repeat' (first | wp_done | wp_step)))

end CaseStudies.AlloyRlp.Proofs
