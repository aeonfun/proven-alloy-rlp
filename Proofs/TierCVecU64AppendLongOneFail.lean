module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongFail

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original one-byte long-header failure through the complete callee ABI and RET. -/
theorem pure_tierCVecU64_append_header_long_one_small [RlpTierCHeapPlaced] (s0 : State)
    (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248) (hs : 0 < second.toNat ∧ second.toNat < 56) 
    (p out cursor : BitVec 64) (hb : (first :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 4#64) ∗ memRegion (out + 8#64) 16 ∗
          (cursor ↦₆₄ (p + 2#64)) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length))) := by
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
  have hrem : BitVec.ofNat 64 (tail.length + 2) - 2#64 = BitVec.ofNat 64 tail.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold CalleeSavedPreserved MallocngProcPreserved inputBytes
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  repeat' wp_step
  wp_done


/-- Original one-byte long-header failure through the complete callee ABI and RET. -/
theorem pure_tierCVecU64_append_header_long_one_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248) (hs : 56 ≤ second.toNat) (hf : tail.length < second.toNat)
    (p out cursor : BitVec 64) (hb : (first :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16 ∗
          (cursor ↦₆₄ (p + 2#64)) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length))) := by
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
  have hrem : BitVec.ofNat 64 (tail.length + 2) - 2#64 = BitVec.ofNat 64 tail.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold CalleeSavedPreserved MallocngProcPreserved inputBytes
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  repeat' wp_step
  wp_done


/-- Original one-byte long-header failure through the complete callee ABI and RET. -/
theorem pure_tierCVecU64_append_header_long_one_string [RlpTierCHeapPlaced] (s0 : State)
    (first second : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184) (hs : 56 ≤ second.toNat) (hf : second.toNat ≤ tail.length)
    (p out cursor : BitVec 64) (hb : (first :: second :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: second :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: second :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 6#64) ∗ memRegion (out + 8#64) 16 ∗
          (cursor ↦₆₄ (p + 2#64)) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length))) := by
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
  have hrem : BitVec.ofNat 64 (tail.length + 2) - 2#64 = BitVec.ofNat 64 tail.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold CalleeSavedPreserved MallocngProcPreserved inputBytes
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  repeat' wp_step
  wp_done


end CaseStudies.AlloyRlp.Proofs
