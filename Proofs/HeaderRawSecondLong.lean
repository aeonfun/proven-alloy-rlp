module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondShort

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

set_option hygiene false in
macro "raw_second_long_facts " first:ident "," width:term : tactic =>
  `(tactic| (
    raw_second_short_facts $first
    have hcmp : (184#32).ule (BitVec.zeroExtend 32 ($first).toBitVec) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ($first).toBitVec + 8#32) &&& 255#64)) =
          false := by bv_bits
    have hwidth : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ($first).toBitVec -
          (if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true
            then 4294967287#32 else 4294967223#32)) &&& 255#64 =
        BitVec.ofNat 64 $width := by bv_bits))

set_option hygiene false in
macro "raw_second_long_body_case " first:ident "," field:term "," width:term "," below:term : tactic =>
  `(tactic| (
    have hvLarge : 56 ≤ bigEndian $field := by
      apply heap_be_long_large $field (by simp)
      simpa using hz
    raw_second_long_facts $first, $width
    have hwidthfit : (BitVec.ofNat 64 ($first :: ($field ++ tail)).length - 1#64).ult
        (BitVec.ofNat 64 $width) = false := by
      simp only [List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hd0 : 0 < d0.toNat := by
        have hn : d0.toNat ≠ 0 := by
          intro he; apply hz
          exact UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq he)
        omega
      bv_arith
    have hbound := bigEndian_fits $field (by simp)
    have hlarge : (BitVec.ofNat 64 (bigEndian $field)).ult 56#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 ($first :: ($field ++ tail)).length -
        BitVec.ofNat 64 (1 + $width)).ult (BitVec.ofNat 64 (bigEndian $field)) = $below := by
      simp only [List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    have hlength : ($first :: ($field ++ tail)).length = tail.length + (1 + $width) := by simp
    simp only [hlength, Nat.reduceAdd] at hx8 hwidthfit hbody
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hbody hlarge
    simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons]))

set_option hygiene false in
macro "raw_second_long_body " first:ident "," field:term "," width:term : tactic =>
  `(tactic| raw_second_long_body_case $first, $field, $width, false)

/-- Two-byte child length fields use the real byte-reversal fast path. -/
theorem raw_second_long_two [RlpRawPlaced] (s0 : State)
    (first d0 d1 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 185 ∨ first.toNat = 249) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1] ≤ tail.length)
    (hb : (first :: d0 :: d1 :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: d0 :: d1 :: tail).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: d0 :: d1 :: tail))
      (fun sf => rawSecondHeaderPost s0 sf (first :: d0 :: d1 :: tail)
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1]⟩ 3) := by
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro he; apply hz
      exact UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq he)
    omega
  raw_second_long_facts first, 2
  have hwidthfit : (BitVec.ofNat 64 (first :: d0 :: d1 :: tail).length - 1#64).ult 2#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
  have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
  have hbound := bigEndian_fits [d0, d1] (by simp)
  have hd0b : d0.toNat < 256 := d0.toBitVec.isLt
  have hd1b : d1.toNat < 256 := d1.toBitVec.isLt
  have hlarge : (BitVec.ofNat 64 (bigEndian [d0, d1])).ult 56#64 = false := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at *
    bv_arith
  have hbody : (BitVec.ofNat 64 (first :: d0 :: d1 :: tail).length - 3#64).ult
      (BitVec.ofNat 64 (bigEndian [d0, d1])) = false := by
    simp only [List.length_cons] at *; bv_arith
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hbody hlarge
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 25 wp_step
  simp only [pair_length]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, pair_length,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, Nat.add_sub_cancel]
  wp_done

/-- Three-byte child field, through the actual byte-fold loop. -/
theorem raw_second_long_three [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 186 ∨ first.toNat = 250) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1, d2] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: ([d0, d1, d2] ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: ([d0, d1, d2] ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: ([d0, d1, d2] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2]⟩ 4) := by
  raw_second_long_body first, [d0, d1, d2], 3
  iterate 41 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

theorem raw_second_long_one [RlpRawPlaced] (s0 : State)
    (first d0 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248) (hd0 : 56 ≤ d0.toNat)
    (hf : bigEndian [d0] ≤ tail.length)
    (hb : (first :: d0 :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: d0 :: tail).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: d0 :: tail))
      (fun sf => rawSecondHeaderPost s0 sf (first :: d0 :: tail)
        ⟨decide (248 ≤ first.toNat), bigEndian [d0]⟩ 2) := by
  raw_second_long_facts first, 1
  have hwidthfit : (BitVec.ofNat 64 (first :: d0 :: tail).length - 1#64).ult 1#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
  have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
  have hbound := bigEndian_fits [d0] (by simp)
  have hd0b : d0.toNat < 256 := d0.toBitVec.isLt
  have hlarge : (BitVec.ofNat 64 (bigEndian [d0])).ult 56#64 = false := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at *
    bv_arith
  have hbody : (BitVec.ofNat 64 (first :: d0 :: tail).length - 2#64).ult
      (BitVec.ofNat 64 (bigEndian [d0])) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hbodyByte : (BitVec.ofNat 64 (first :: d0 :: tail).length - 2#64).ult
      (BitVec.zeroExtend 64 d0.toBitVec) = false := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
      List.length_cons] at *
    bv_arith
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hbody hlarge
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 28 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, pair_length,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, Nat.add_sub_cancel]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
