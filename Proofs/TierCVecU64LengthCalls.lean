module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Length
public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- State outside the length wrapper's own saved registers and loop scratch. -/
def tierCWordLengthEntryStable (s0 sf : State) : Prop :=
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

@[simp, arm64_norm, wp_norm] theorem tierCWordLength_marker_call [RlpTierCHeapPlaced] :
    nestedPl17.base + 56#64 +
      (nestedPl17.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" -
        nestedPl17.base - 56#64) = nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl17.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl17, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCWordLength_malloc_call [RlpTierCHeapPlaced] :
    nestedPl17.base + 64#64 +
      (nestedPl17.ρ "malloc" - nestedPl17.base - 64#64) = nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl17.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl17, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCWordLength_memcpy_call [RlpTierCHeapPlaced] :
    nestedPl17.base + 92#64 +
      (nestedPl17.ρ "memcpy" - nestedPl17.base - 92#64) = nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : nestedPl17.ρ "memcpy" = nestedMpl.base 19 := by
    simp [nestedPl17, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCWordLength_free_call [RlpTierCHeapPlaced] :
    nestedPl17.base + 148#64 +
      (nestedPl17.ρ "free" - nestedPl17.base - 148#64) = nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl17.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl17, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Nonempty borrowed words enter stock malloc with the exact copy size.
Both capacity-overflow checks are excluded by the reviewed byte-size bound;
the real compiler marker executes and the full 48-byte frame is retained. -/
theorem tierCVecU64_length_enter [RlpTierCHeapPlaced] (s0 : State)
    (input : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : 8 * length < 2^63)
    (hpc : s0.pc = nestedPl17.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = input) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl17.base + 68#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (8 * length) ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (8 * length) ∧
        sf.readReg64 .x21 = input ∧ sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        tierCWordLengthEntryStable s0 sf)
        (tierCWordLengthSaved (s0.sp - 48#64) s0)) := by
  have hshift : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_arith
  have hhigh : BitVec.ofNat 64 length >>> 61 = 0#64 := by bv_arith
  have hmax : (9223372036854775800#64).ult (BitVec.ofNat 64 (8 * length)) = false := by bv_arith
  have hnz : BitVec.ofNat 64 (8 * length) ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCWordLengthSaved
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold tierCWordLengthEntryStable MallocngProcPreserved
  wp_done

/-- Successful malloc resumes at the actual copy call, with the borrowed
source, owned destination and exact byte count in the memcpy ABI registers. -/
theorem tierCVecU64_length_copy_request [RlpTierCHeapPlaced] (s0 : State)
    (input data : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedPl17.base + 68#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * length))
    (hx21 : s0.readReg64 .x21 = input)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (nestedMpl.base 19) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 * length) ∧
        sf.readReg64 .x20 = data ∧ sf.readReg64 .lr = nestedPl17.base + 96#64 ∧
        sf.sp = s0.sp ∧ heapU64FinishStable s0 sf) emp) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x19, Reg.x21, Reg.x22] at hx0 hx19 hx21 hx22
  unfold heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- After memcpy the real loop initialization uses the owned copy's pointer. -/
theorem tierCVecU64_length_loop_enter [RlpTierCHeapPlaced] (s0 : State) (data : BitVec 64)
    (hpc : s0.pc = nestedPl17.base + 96#64) (hrun : s0.status = .Running)
    (hx20 : s0.readReg64 .x20 = data) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (nestedPl17.base + 108#64) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x8 = 9#64 ∧ sf.readReg64 .x9 = data ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ tierCWordLengthStable s0 sf) emp) := by
  simp only [Reg.x20] at hx20
  unfold tierCWordLengthStable heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The loop passes its original owned copy to actual stock free. -/
theorem tierCVecU64_length_free_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl17.base + 140#64) (hrun : s0.status = .Running)
    (hx20 : s0.readReg64 .x20 = data) (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (nestedMpl.base 21) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = nestedPl17.base + 152#64 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.sp = s0.sp ∧ heapU64FinishStable s0 sf) emp) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x20, Reg.x22] at hx20 hx22
  unfold heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Empty input takes the real allocation-free branch and returns the exact
one-byte list length, restoring the full 48-byte frame and all ABI registers. -/
theorem tierCVecU64_length_empty [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl17.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf => sf.readReg64 .x0 = 1#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (memRegion (s0.sp - 48#64) 48)) := by
  simp only [Reg.x1] at hx1
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
    memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
    memRegion_split_sub s0.sp 16 8 8]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
