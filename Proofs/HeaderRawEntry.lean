module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawLongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Successful outer-list header at the actual cache-initialization entry. -/
def rawEntryPost (entry sf : State) (bytes : List UInt8) (off len : Nat) (Q : SepProp) : Prop :=
  sf.sp = entry.sp - 656#64 ∧ sf.readReg64 .x29 = entry.sp - 96#64 ∧
  sf.readReg64 .x0 = entry.readReg64 .x0 ∧ sf.readReg64 .x1 = entry.readReg64 .x1 ∧
  sf.readReg64 .x2 = entry.readReg64 .x2 ∧
  sf.readReg64 .x19 = entry.readReg64 .x0 + BitVec.ofNat 64 off ∧
  sf.readReg64 .x24 = BitVec.ofNat 64 len ∧
  sf.readReg64 .x23 = BitVec.ofNat 64 (bytes.length - (off + len)) ∧
  sf.readReg64 .x20 = entry.readReg64 .x20 ∧ sf.readReg64 .x21 = entry.readReg64 .x21 ∧
  sf.readReg64 .x22 = entry.readReg64 .x22 ∧
  sf.readReg64 .x25 = entry.readReg64 .x25 ∧ sf.readReg64 .x26 = entry.readReg64 .x26 ∧
  sf.readReg64 .x27 = entry.readReg64 .x27 ∧ sf.readReg64 .x28 = entry.readReg64 .x28 ∧
  sf.readReg64 .lr = entry.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs entry ∧
  MallocngProcPreserved entry sf ∧
  (Q ⊢ inputBytes (entry.readReg64 .x0) bytes ∗ memRegion (entry.sp - 656#64) 560 ∗
    rawSavedRegs (entry.sp - 96#64) entry)

/-- The real prologue and complete short outer-list header, stopping before
cache initialization. Payload contents and outside suffix are arbitrary. -/
theorem raw_entry_short_list [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : first.toNat - 192 ≤ tail.length)
    (hb : (first :: tail).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: tail).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: tail) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: tail) 1 (first.toNat - 192)) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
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
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 26 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

set_option hygiene false in
macro "raw_entry_long_facts " first:ident "," field:term "," width:term : tactic =>
  `(tactic| (
    have hp : (184 ≤ ($first).toNat ∧ ($first).toNat ≤ 191) ∨ 248 ≤ ($first).toNat := by omega
    have hwidthNat : rawLongWidth $first = $width := by simp [rawLongWidth, hprefix]
    let rest : List UInt8 := $field ++ tail
    have hrestlen : rest.length = tail.length + $width := by simp [rest]
    raw_long_entry $first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ($first).toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by bv_bits
    have hcompare : (BitVec.ofNat 64 (rawLongWidth $first)).ule
        (BitVec.ofNat 64 ($first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, rest, List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hn : 0 < d0.toNat := by
        have hne : d0.toNat ≠ 0 := by
          intro he; apply hz
          exact UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq he)
        omega
      bv_arith
    have hbound := bigEndian_fits $field (by simp)
    have hsmall : (BitVec.ofNat 64 (bigEndian $field)).ule 55#64 = false := by bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 ($first :: rest).length - BitVec.ofNat 64 (1 + $width)) = true := by
      simp only [rest, List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    have hremaining : BitVec.ofNat 64 ($first :: rest).length - BitVec.ofNat 64 (1 + $width) -
        BitVec.ofNat 64 (bigEndian $field) =
        BitVec.ofNat 64 (($first :: rest).length - ((1 + $width) + bigEndian $field)) := by
      simp only [rest, List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    simp only [rest, List.cons_append, List.nil_append] at hremaining
    simp only [List.length_cons, List.length_nil, bigEndian, List.foldl_cons,
      List.foldl_nil, Nat.mul_zero, Nat.zero_add, Nat.reduceAdd] at hremaining
    have hlistflag : (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)).ule 247#32 = false := by bv_arith
    simp only [rest, List.cons_append, List.nil_append, List.length_cons, List.length_nil, hwidthNat] at hx1 hnz hcompare hbody
    simp only [rest, List.cons_append, List.nil_append, inputBytes, List.map_cons, pointsToBytesRO_cons]))

theorem raw_entry_long_one [RlpRawPlaced] (s0 : State)
    (first d0 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 248) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0]) (hf : bigEndian [d0] ≤ tail.length)
    (hb : (first :: ([d0] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0] ++ tail)) 2 (bigEndian [d0])) := by
  raw_entry_long_facts first, [d0], 1
  have hbodyByte : (BitVec.zeroExtend 64 d0.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = true := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
      rest, List.length_cons] at *; bv_arith
  have hlargeByte : (56#64).ule (BitVec.zeroExtend 64 d0.toBitVec) = true := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hvLarge
    bv_arith
  have hbodyByteUlt : (BitVec.ofNat 64 (first :: d0 :: tail).length - 2#64).ult
      (BitVec.zeroExtend 64 d0.toBitVec) = false := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
      List.length_cons] at hf hb ⊢
    bv_arith
  simp only [rest, List.length_cons] at hbodyByte hbodyByteUlt
  iterate 44 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_two [RlpRawPlaced] (s0 : State)
    (first d0 d1 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 249) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1]) (hf : bigEndian [d0, d1] ≤ tail.length)
    (hb : (first :: ([d0, d1] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1] ++ tail)) 3 (bigEndian [d0, d1])) := by
  raw_entry_long_facts first, [d0, d1], 2
  iterate 38 wp_step
  simp only [pair_length]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_three [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 250) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1, d2]) (hf : bigEndian [d0, d1, d2] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1, d2] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1, d2] ++ tail)) 4 (bigEndian [d0, d1, d2])) := by
  raw_entry_long_facts first, [d0, d1, d2], 3
  iterate 54 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_four [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 251) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1, d2, d3]) (hf : bigEndian [d0, d1, d2, d3] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1, d2, d3] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1, d2, d3] ++ tail)) 5 (bigEndian [d0, d1, d2, d3])) := by
  raw_entry_long_facts first, [d0, d1, d2, d3], 4
  iterate 58 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_five [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 252) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1, d2, d3, d4]) (hf : bigEndian [d0, d1, d2, d3, d4] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1, d2, d3, d4] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1, d2, d3, d4] ++ tail)) 6 (bigEndian [d0, d1, d2, d3, d4])) := by
  raw_entry_long_facts first, [d0, d1, d2, d3, d4], 5
  iterate 62 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_six [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 253) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5]) (hf : bigEndian [d0, d1, d2, d3, d4, d5] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5] ++ tail)) 7 (bigEndian [d0, d1, d2, d3, d4, d5])) := by
  raw_entry_long_facts first, [d0, d1, d2, d3, d4, d5], 6
  iterate 66 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_seven [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 254) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5, d6]) (hf : bigEndian [d0, d1, d2, d3, d4, d5, d6] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5, d6] ++ tail)) 8 (bigEndian [d0, d1, d2, d3, d4, d5, d6])) := by
  raw_entry_long_facts first, [d0, d1, d2, d3, d4, d5, d6], 7
  iterate 70 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

theorem raw_entry_long_eight [RlpRawPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 255) (hz : d0 ≠ 0)
    (hvLarge : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) (hf : bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 408#64) s0
      (inputBytes (s0.readReg64 .x0) (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)) ∗ memRegion (s0.sp - 656#64) 656)
      (fun sf => rawEntryPost s0 sf (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)) 9 (bigEndian [d0, d1, d2, d3, d4, d5, d6, d7])) := by
  raw_entry_long_facts first, [d0, d1, d2, d3, d4, d5, d6, d7], 8
  iterate 74 wp_step
  simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] at hsmall hbody
  iterate 8 wp_step
  unfold rawEntryPost rawSavedRegs MallocngProcPreserved
  simp only [inputBytes, List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons,
    bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
