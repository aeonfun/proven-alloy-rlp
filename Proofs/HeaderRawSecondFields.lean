module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondLong

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem raw_second_long_four [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 187 ∨ first.toNat = 251) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1, d2, d3] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3] ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: ([d0, d1, d2, d3] ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: ([d0, d1, d2, d3] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3]⟩ 5) := by
  raw_second_long_body first, [d0, d1, d2, d3], 4
  iterate 45 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done


theorem raw_second_long_five [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 188 ∨ first.toNat = 252) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1, d2, d3, d4] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4] ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: ([d0, d1, d2, d3, d4] ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4]⟩ 6) := by
  raw_second_long_body first, [d0, d1, d2, d3, d4], 5
  iterate 49 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done


theorem raw_second_long_six [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 189 ∨ first.toNat = 253) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1, d2, d3, d4, d5] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4, d5]⟩ 7) := by
  raw_second_long_body first, [d0, d1, d2, d3, d4, d5], 6
  iterate 53 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done


theorem raw_second_long_seven [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 190 ∨ first.toNat = 254) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1, d2, d3, d4, d5, d6] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4, d5, d6]⟩ 8) := by
  raw_second_long_body first, [d0, d1, d2, d3, d4, d5, d6], 7
  iterate 57 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done


theorem raw_second_long_eight [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 191 ∨ first.toNat = 255) (hz : d0 ≠ 0)
    (hf : bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]⟩ 9) := by
  raw_second_long_body first, [d0, d1, d2, d3, d4, d5, d6, d7], 8
  iterate 61 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  iterate 5 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
    List.length_cons, List.length_append, List.length_nil, Nat.add_sub_cancel]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
