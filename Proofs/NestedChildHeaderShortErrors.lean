module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderFail
public import CaseStudies.AlloyRlp.Proofs.NestedChildLongOne

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Empty input follows the real header-too-short branch without a load from
its input pointer, restores the whole child frame and returns the Rust error. -/
theorem pure_nestedChild_header_empty [RlpTierCHeapPlaced] (s0 : State)
    (p out slice : BitVec 64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p [] ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p [] ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out 2#64 ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 [] p out slice 2#64 hsp
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.length_nil, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- Every literal is rejected by the actual list-kind check; no allocation is reached. -/
theorem pure_nestedChild_header_literal [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (6#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: tail) p out slice 6#64 hsp
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- Actual short-string header path, including cursor stores, through the exact Rust error RET. -/
theorem pure_nestedChild_header_short_string_fit [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129)
    (hfit : first.toNat - 128 ≤ tail.length)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (6#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: tail) p out slice 6#64 hsp
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hsize : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
  have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith
  have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- Actual short-string header path, including cursor stores, through the exact Rust error RET. -/
theorem pure_nestedChild_header_short_string_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129)
    (hfit : tail.length < first.toNat - 128)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (2#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: tail) p out slice 2#64 hsp
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hsize : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
  have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith
  have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- An explicit one-byte string with no payload returns the actual truncation error. -/
theorem pure_nestedChild_header_one_empty [RlpTierCHeapPlaced] (s0 : State)
    
    (p out slice : BitVec 64) (hb : ([129]).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p ([129]) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 ([129]).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p ([129]) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (2#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 [129] p out slice 2#64 hsp
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- Actual explicit one-byte string decoding, including the signed-byte canonicality test. -/
theorem pure_nestedChild_header_one_noncanonical [RlpTierCHeapPlaced] (s0 : State)
    (second : UInt8) (tail : List UInt8) (hp : second.toNat < 128)
    (p out slice : BitVec 64) (hb : (129 :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (129 :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (129 :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (129 :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (3#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (129 :: second :: tail) p out slice 3#64 hsp
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- Actual explicit one-byte string decoding, including the signed-byte canonicality test. -/
theorem pure_nestedChild_header_one_string [RlpTierCHeapPlaced] (s0 : State)
    (second : UInt8) (tail : List UInt8) (hp : 128 ≤ second.toNat)
    (p out slice : BitVec 64) (hb : (129 :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (129 :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (129 :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (129 :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (6#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (129 :: second :: tail) p out slice 6#64 hsp
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = true := by bv_bits
  have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

/-- Every truncated short list follows the actual header error branch and restores the full ABI. -/
theorem pure_nestedChild_header_short_list_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247) (hfit : tail.length < first.toNat - 192)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (2#64) ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: tail) p out slice 2#64 hsp
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (first.toNat - 192)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))

end CaseStudies.AlloyRlp.Proofs
