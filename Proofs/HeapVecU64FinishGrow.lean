module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Grow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def heapU64FinishStable (s0 sf : State) : Prop :=
  sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def heapU64FinishSaved (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x21) ∗ memRegion (sp + 24#64) 8 ∗
    ((sp + 32#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 40#64) ↦₆₄ entry.readReg64 .x19)

@[simp, arm64_norm, wp_norm] theorem heapU64Finish_realloc_call [RlpHeapPlaced] :
    heapPl8.base + 172#64 +
      (heapPl8.ρ "realloc" - heapPl8.base - 172#64) = heapMpl.base 52 := by
  have hl : lookupBlockSym "realloc" alloyRlpHeapMultiLib.blocks = some (52, 0) := by decide
  have ha : heapPl8.ρ "realloc" = heapMpl.base 52 := by
    simp [heapPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real width-eight finish_grow reaches stock realloc directly.
Multiplication overflow and both high-alignment fallbacks are excluded by the
proved request bounds and the actual element alignment, not allocator success. -/
theorem heapVecU64_finish_realloc_enter [RlpHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^60)
    (hpc : s0.pc = heapPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64) :
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (heapMpl.base 52) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = heapPl8.base + 176#64 ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  have hhigh : BitVec.truncate 64
      ((8#128 * BitVec.zeroExtend 128 (BitVec.ofNat 64 capacity)) >>> 64) = 0#64 := by
    bv_arith
  have hmul : 8#64 * BitVec.ofNat 64 capacity = BitVec.ofNat 64 (8 * capacity) := by bv_arith
  have hlimit : (BitVec.ofNat 64 (8 * capacity)).ule (9223372036854775800#64) = true := by bv_arith
  have halign : (8#64).ule (BitVec.ofNat 64 (8 * capacity)) = true := by bv_arith
  have hnz : BitVec.ofNat 64 oldCapacity ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5] at hx0 hx1 hx2 hx3 hx4 hx5
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64FinishSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The first allocation follows the same checked size arithmetic to the real
compiler-marker call. The allocator frame is untouched throughout this prefix. -/
theorem heapVecU64_finish_alloc_enter [RlpHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^60)
    (hpc : s0.pc = heapPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64) :
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (heapPl8.base + 116#64) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  have hhigh : BitVec.truncate 64
      ((8#128 * BitVec.zeroExtend 128 (BitVec.ofNat 64 capacity)) >>> 64) = 0#64 := by
    bv_arith
  have hmul : 8#64 * BitVec.ofNat 64 capacity = BitVec.ofNat 64 (8 * capacity) := by bv_arith
  have hlimit : (BitVec.ofNat 64 (8 * capacity)).ule (9223372036854775800#64) = true := by bv_arith
  have hnz : BitVec.ofNat 64 (8 * capacity) ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5] at hx0 hx1 hx3 hx4 hx5
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64FinishSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
