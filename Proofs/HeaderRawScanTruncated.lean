module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem raw_scan_long_two_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 185 ∨ first.toNat = 249) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1])
    (hb : (first :: d0 :: d1 :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: d0 :: d1 :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: d0 :: d1 :: tail))
      (fun sf => rawScanHeaderPost s0 sf (first :: d0 :: d1 :: tail)
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1]⟩ 3) := by
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro he; apply hz
      exact UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq he)
    omega
  raw_scan_long_facts first, 2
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
      (BitVec.ofNat 64 (bigEndian [d0, d1])) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hbody hlarge
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 25 wp_step
  simp only [pair_length]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, pair_length,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_three_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 186 ∨ first.toNat = 250) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1, d2])
    (hb : (first :: ([d0, d1, d2] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: ([d0, d1, d2] ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: ([d0, d1, d2] ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: ([d0, d1, d2] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2]⟩ 4) := by
  raw_scan_long_body_case first, [d0, d1, d2], 3, true
  iterate 41 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_one_truncated [RlpRawPlaced] (s0 : State)
    (first d0 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248) (hd0 : 56 ≤ d0.toNat)
    (hf : tail.length < bigEndian [d0])
    (hb : (first :: d0 :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: d0 :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: d0 :: tail))
      (fun sf => rawScanHeaderPost s0 sf (first :: d0 :: tail)
        ⟨decide (248 ≤ first.toNat), bigEndian [d0]⟩ 2) := by
  raw_scan_long_facts first, 1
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
      (BitVec.ofNat 64 (bigEndian [d0])) = true := by
    simp only [List.length_cons] at *; bv_arith
  have hbodyByte : (BitVec.ofNat 64 (first :: d0 :: tail).length - 2#64).ult
      (BitVec.zeroExtend 64 d0.toBitVec) = true := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
      List.length_cons] at *
    bv_arith
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hbody hlarge
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 28 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, pair_length,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_four_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 187 ∨ first.toNat = 251) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1, d2, d3])
    (hb : (first :: ([d0, d1, d2, d3] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3] ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: ([d0, d1, d2, d3] ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: ([d0, d1, d2, d3] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3]⟩ 5) := by
  raw_scan_long_body_case first, [d0, d1, d2, d3], 4, true
  iterate 45 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_five_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 188 ∨ first.toNat = 252) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1, d2, d3, d4])
    (hb : (first :: ([d0, d1, d2, d3, d4] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4] ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: ([d0, d1, d2, d3, d4] ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4]⟩ 6) := by
  raw_scan_long_body_case first, [d0, d1, d2, d3, d4], 5, true
  iterate 49 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_six_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 189 ∨ first.toNat = 253) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1, d2, d3, d4, d5])
    (hb : (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4, d5]⟩ 7) := by
  raw_scan_long_body_case first, [d0, d1, d2, d3, d4, d5], 6, true
  iterate 53 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_seven_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 190 ∨ first.toNat = 254) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6])
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4, d5, d6]⟩ 8) := by
  raw_scan_long_body_case first, [d0, d1, d2, d3, d4, d5, d6], 7, true
  iterate 57 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

theorem raw_scan_long_eight_truncated [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 191 ∨ first.toNat = 255) (hz : d0 ≠ 0)
    (hf : tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6, d7])
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]⟩ 9) := by
  raw_scan_long_body_case first, [d0, d1, d2, d3, d4, d5, d6, d7], 8, true
  iterate 61 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
