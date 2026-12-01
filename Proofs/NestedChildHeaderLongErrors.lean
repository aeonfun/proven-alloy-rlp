module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderFail
public import CaseStudies.AlloyRlp.Proofs.NestedChildLongOne

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All eight long header widths check available length bytes before loading the length field. -/
theorem pure_nestedChild_header_long_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first)
    (p out slice : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out 2#64 ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: tail) p out slice 2#64 hsp
  heap_long_entry first tail
  have hlistExec : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidthExec : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth; split <;> bv_bits
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hcompareExec : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (heapLongWidth first)) = true := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (nested_child_step_before_target; wp_steps)
  wp_done

/-- Every complete long length field with a leading zero returns the actual noncanonical-size error. -/
theorem pure_nestedChild_header_long_zero [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1)
    (p out slice : BitVec 64) (hb : (first :: 0 :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: 0 :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: 0 :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: 0 :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out 1#64 ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: 0 :: tail) p out slice 1#64 hsp
  let rest : List UInt8 := 0 :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hlistExec : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidthExec : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth; split <;> bv_bits
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [List.length_cons, rest] at *; bv_arith
  have hcompareExec : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (heapLongWidth first)) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (nested_child_step_before_target; wp_steps)
  wp_done

/-- Actual one-byte long length parsing and the exact size, truncation or list-kind error. -/
theorem pure_nestedChild_header_long_one_small [RlpTierCHeapPlaced] (s0 : State)
    (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248) (hs : 0 < second.toNat ∧ second.toNat < 56) 
    (p out slice : BitVec 64) (hb : (first :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out 4#64 ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: second :: tail) p out slice 4#64 hsp
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heapLongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hlistExec : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidthExec : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth; split <;> bv_bits
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, rest, List.length_cons] at *; bv_arith
  simp only [hwidthNat] at hwidthExec hwidth
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = true := by bv_arith
  have hlargeExec : (56#64).ule (BitVec.zeroExtend 64 second.toBitVec) = false := by bv_arith
  have hcompareExec : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (1)) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (nested_child_step_before_target; wp_steps)
  wp_done

/-- Actual one-byte long length parsing and the exact size, truncation or list-kind error. -/
theorem pure_nestedChild_header_long_one_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248) (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat)
    (p out slice : BitVec 64) (hb : (first :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out 2#64 ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: second :: tail) p out slice 2#64 hsp
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heapLongWidth first = 1 := by
    rcases hprefix with hp | hp <;> simp [heapLongWidth, hp]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hlistExec : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidthExec : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth; split <;> bv_bits
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, rest, List.length_cons] at *; bv_arith
  simp only [hwidthNat] at hwidthExec hwidth
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hlargeExec : (56#64).ule (BitVec.zeroExtend 64 second.toBitVec) = true := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  have hcompareExec : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (1)) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  have hbodyExec : (BitVec.ofNat 64 (first :: second :: tail).length - 2#64).ult
      (BitVec.zeroExtend 64 second.toBitVec) = true := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (nested_child_step_before_target; wp_steps)
  wp_done

/-- Actual one-byte long length parsing and the exact size, truncation or list-kind error. -/
theorem pure_nestedChild_header_long_one_string [RlpTierCHeapPlaced] (s0 : State)
    (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length)
    (p out slice : BitVec 64) (hb : (first :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out 6#64 ∗ memRegion slice 16)) := by
  apply pure_nestedChild_header_fail_complete s0 (first :: second :: tail) p out slice 6#64 hsp
  have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
  have hwidthNat : heapLongWidth first = 1 := by
    simp [heapLongWidth, hprefix]
  let rest : List UInt8 := second :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hlistExec : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidthExec : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth; split <;> bv_bits
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [hwidthNat, rest, List.length_cons] at *; bv_arith
  simp only [hwidthNat] at hwidthExec hwidth
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 second.toBitVec).ule 55#64 = false := by bv_arith
  have hlargeExec : (56#64).ule (BitVec.zeroExtend 64 second.toBitVec) = true := by bv_arith
  have hbody : (BitVec.zeroExtend 64 second.toBitVec).ule
      (BitVec.ofNat 64 (first :: rest).length - 2#64) = true := by
    simp only [rest, List.length_cons] at *; bv_arith
  have hstring32 : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ult 248#32 = true := by
    bv_arith
  have hcompareExec : (BitVec.ofNat 64 (first :: rest).length - 1#64).ult
      (BitVec.ofNat 64 (1)) = false := by
    simp only [rest, List.length_cons] at *; bv_arith
  have hbodyExec : (BitVec.ofNat 64 (first :: second :: tail).length - 2#64).ult
      (BitVec.zeroExtend 64 second.toBitVec) = false := by
    simp only [List.length_cons] at *; bv_arith
  unfold nestedChildHeaderFailRegs nestedChildHeaderFailMemory nestedChildSaved MallocngProcPreserved inputBytes
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (nested_child_step_before_target; wp_steps)
  wp_done

end CaseStudies.AlloyRlp.Proofs
