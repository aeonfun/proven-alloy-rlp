module

public import CaseStudies.AlloyRlp.Proofs.NestedVecShortEntry
public import CaseStudies.AlloyRlp.Proofs.NestedVecLongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The shared canonical long-header post, before any child is inspected. -/
def nestedVecLongEntryGoal [RlpTierCHeapPlaced] (s0 : State) (first : UInt8)
    (field payload suffix : List UInt8) (p out : BitVec 64) : Prop :=
  SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 396#64) s0
    (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗ memRegion (s0.sp - 160#64) 160)
    (sepPost (fun sf => nestedVecEntryRegs s0 sf out
      (first :: (field ++ (payload ++ suffix))).length suffix.length)
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        nestedVecLoopLocals (s0.sp - 160#64) (p + BitVec.ofNat 64 (1 + field.length)) 8#64 0 0 payload.length ∗
        memRegion (s0.sp - 160#64) 8 ∗ memRegion (s0.sp - 112#64) 32 ∗
        nestedVecSaved (s0.sp - 160#64) s0))

theorem nestedVec_pair_length_nat (a b : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (rev32_64
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32
                    (BitVec.ofNat 64 a.toNat |||
                      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec <<< 8)))))) >>> 16)) =
      BitVec.ofNat 64 (256 * a.toNat + b.toNat) := by
  simpa only [byte_zext] using pair_length a b

set_option hygiene false in
macro "nested_vec_long_enter " field:term "," width:term : tactic =>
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
    unfold nestedVecLongEntryGoal inputBytes nestedVecEntryRegs nestedVecLoopLocals nestedVecSaved MallocngProcPreserved
    simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
    simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsize hsmall hlargeB hbody hbodyBelow hrem
    try simp only [pair_length]
    try simp only [byte_zext, nestedVec_pair_length_nat, BitVec.or_zero, fold_byte_nat]
    try simp only [hwidthPlain, ← hsize]
    repeat' (first | wp_done | wp_step)))

end CaseStudies.AlloyRlp.Proofs
