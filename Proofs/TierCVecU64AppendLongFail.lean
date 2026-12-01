module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderFail
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderLongErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original long-header failure through every actual callee instruction and RET. -/
theorem pure_tierCVecU64_append_header_long_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first)
    (p out cursor : BitVec 64) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16 ∗
          (cursor ↦₆₄ (p + 1#64)) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (tail.length)))) := by
  heap_long_entry first tail
  have hrem : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by bv_arith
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
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold CalleeSavedPreserved MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  repeat' wp_step
  wp_done


/-- Original long-header failure through every actual callee instruction and RET. -/
theorem pure_tierCVecU64_append_header_long_zero [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1)
    (p out cursor : BitVec 64) (hb : (first :: 0 :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: 0 :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: 0 :: tail).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: 0 :: tail) ∗ memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 1#64) ∗ memRegion (out + 8#64) 16 ∗
          (cursor ↦₆₄ (p + 1#64 + BitVec.ofNat 64 (heapLongWidth first))) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (tail.length + 1 - heapLongWidth first)))) := by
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
  have hrem : BitVec.ofNat 64 (tail.length + 2) - 1#64 - BitVec.ofNat 64 (heapLongWidth first) =
      BitVec.ofNat 64 (tail.length + 1 - heapLongWidth first) := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold CalleeSavedPreserved MallocngProcPreserved inputBytes
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  repeat' wp_step
  wp_done


end CaseStudies.AlloyRlp.Proofs
