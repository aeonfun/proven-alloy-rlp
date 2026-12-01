module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputEmpty
public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedInputSaved (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x28) ∗ ((sp + 24#64) ↦₆₄ entry.readReg64 .x27) ∗
    ((sp + 32#64) ↦₆₄ entry.readReg64 .x26) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .x25) ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .x24) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 72#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 88#64) ↦₆₄ entry.readReg64 .x19)

def nestedInputLoopStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

@[simp, arm64_norm, wp_norm] theorem nestedInput_outer_marker_call [RlpTierCHeapPlaced] :
    nestedPl9.base + 80#64 +
      (nestedPl9.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - nestedPl9.base - 80#64) =
        nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl9.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl9, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedInput_outer_malloc_call [RlpTierCHeapPlaced] :
    nestedPl9.base + 88#64 + (nestedPl9.ρ "malloc" - nestedPl9.base - 88#64) =
      nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl9.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedInput_child_marker_call [RlpTierCHeapPlaced] :
    nestedPl9.base + 152#64 +
      (nestedPl9.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - nestedPl9.base - 152#64) =
        nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl9.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl9, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedInput_child_malloc_call [RlpTierCHeapPlaced] :
    nestedPl9.base + 160#64 + (nestedPl9.ρ "malloc" - nestedPl9.base - 160#64) =
      nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl9.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedInput_memcpy_call [RlpTierCHeapPlaced] :
    nestedPl9.base + 180#64 + (nestedPl9.ρ "memcpy" - nestedPl9.base - 180#64) =
      nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : nestedPl9.ρ "memcpy" = nestedMpl.base 19 := by
    simp [nestedPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The actual nonempty helper entry, including the descriptor-size overflow
check, full saved frame and compiler marker, reaches stock malloc. -/
theorem nestedInput_outer_enter [RlpTierCHeapPlaced] (s0 : State)
    (out input : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : 24 * length < 2^63)
    (hpc : s0.pc = nestedPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = input)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 96#64) 96)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧
        sf.readReg64 .lr = nestedPl9.base + 92#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (24 * length) ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 length ∧ sf.readReg64 .x20 = out ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (24 * length) ∧ sf.readReg64 .x23 = input ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (nestedInputSaved (s0.sp - 96#64) s0)) := by
  have hmul : (BitVec.ofNat 64 length + (BitVec.ofNat 64 length <<< 1)) <<< 3 =
      BitVec.ofNat 64 (24 * length) := by bv_arith
  have hlimit : (BitVec.ofNat 64 length).ule 384307168202282325#64 = true := by bv_arith
  have hnz : BitVec.ofNat 64 (24 * length) ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 96 8 88, memRegion_split_sub s0.sp 88 8 80,
      memRegion_split_sub s0.sp 80 8 72, memRegion_split_sub s0.sp 72 8 64,
      memRegion_split_sub s0.sp 64 8 56, memRegion_split_sub s0.sp 56 8 48,
      memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedInputSaved
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

/-- Successful outer allocation initializes both real descriptor cursors and
the exact loop counter. The allocator outcome itself is handled separately. -/
theorem nestedInput_outer_resume [RlpTierCHeapPlaced] (s0 : State)
    (data input : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl9.base + 92#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 length)
    (hx23 : s0.readReg64 .x23 = input) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedPl9.base + 136#64) s0 emp
      (sepPost (fun sf => sf.readReg64 .x21 = data ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x27 = data + 16#64 ∧ sf.readReg64 .x28 = input + 8#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf) emp) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x19, Reg.x23] at hx0 hx19 hx23
  unfold MallocngProcPreserved
  wp_steps
  wp_done

/-- The real child-size guard and borrowed descriptor loads, followed by the
compiler marker, request stock malloc for exactly the nonempty child length. -/
theorem nestedInput_child_enter [RlpTierCHeapPlaced] (s0 : State)
    (record input : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^63)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx28 : s0.readReg64 .x28 = record + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedMpl.base 22) s0
      (pointsTo64RO record input ∗ pointsTo64RO (record + 8#64) (BitVec.ofNat 64 length))
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 length ∧
        sf.readReg64 .lr = nestedPl9.base + 164#64 ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 length ∧ sf.readReg64 .x25 = input ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = record + 8#64 ∧
        nestedInputLoopStable s0 sf)
        (pointsTo64RO record input ∗ pointsTo64RO (record + 8#64) (BitVec.ofNat 64 length))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  have hsign : (BitVec.ofNat 64 length).getLsbD 63 = false := by bv_bits
  simp only [Reg.x28] at hx28
  unfold nestedInputLoopStable
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

/-- After an actual successful child malloc, the helper requests the real
stock memcpy with the borrowed pointer and exact byte count. -/
theorem nestedInput_copy_request [RlpTierCHeapPlaced] (s0 : State)
    (data input : BitVec 64) (length : Nat) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl9.base + 164#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length)
    (hx25 : s0.readReg64 .x25 = input) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedMpl.base 19) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 length ∧
        sf.readReg64 .lr = nestedPl9.base + 184#64 ∧ sf.readReg64 .x24 = data ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x25 = input ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        nestedInputLoopStable s0 sf) emp) := by
  simp only [Reg.x0, Reg.x23, Reg.x25] at hx0 hx23 hx25
  unfold nestedInputLoopStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
