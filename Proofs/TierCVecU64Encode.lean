module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 14 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 235 rebase rho sub [0 → 936]

def wordEncodeSaved (sp : BitVec 64) (entry : State) : SepProp :=
  memRegion sp 48 ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x28) ∗ ((sp + 72#64) ↦₆₄ entry.readReg64 .x27) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x26) ∗ ((sp + 88#64) ↦₆₄ entry.readReg64 .x25) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x24) ∗ ((sp + 104#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 120#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 128#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 136#64) ↦₆₄ entry.readReg64 .x19)

def wordEncodeHighStable (s0 sf : State) : Prop :=
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

@[simp, arm64_norm, wp_norm] theorem wordEncode_copy_marker_call [RlpTierCHeapPlaced] :
    nestedPl14.base + 76#64 +
      (nestedPl14.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - nestedPl14.base - 76#64) =
        nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl14.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl14, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem wordEncode_output_marker_call [RlpTierCHeapPlaced] :
    nestedPl14.base + 228#64 +
      (nestedPl14.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - nestedPl14.base - 228#64) =
        nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl14.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl14, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem wordEncode_copy_malloc_call [RlpTierCHeapPlaced] :
    nestedPl14.base + 84#64 + (nestedPl14.ρ "malloc" - nestedPl14.base - 84#64) =
      nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl14.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem wordEncode_output_malloc_call [RlpTierCHeapPlaced] :
    nestedPl14.base + 236#64 + (nestedPl14.ρ "malloc" - nestedPl14.base - 236#64) =
      nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl14.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Real encoder entry reaches the exact borrowed-copy stock malloc request.
Both signed-size guards are proved; no allocator success is assumed. -/
theorem tierCVecU64_encode_enter [RlpTierCHeapPlaced] (s0 : State)
    (input out : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : 8 * length < 2^63)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = input) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 144#64) 144)
      (sepPost (fun sf => sf.sp = s0.sp - 144#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧
        sf.readReg64 .lr = nestedPl14.base + 88#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (8 * length) ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 * length) ∧ sf.readReg64 .x23 = input ∧
        wordEncodeHighStable s0 sf)
        (wordEncodeSaved (s0.sp - 144#64) s0)) := by
  have hshift : BitVec.ofNat 64 length >>> 61 = 0#64 := by bv_arith
  have hmul : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_arith
  have hlimit : (9223372036854775800#64).ult (BitVec.ofNat 64 (8 * length)) = false := by bv_arith
  have hnz : BitVec.ofNat 64 (8 * length) ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 144 48 96, memRegion_split_sub s0.sp 96 8 88,
      memRegion_split_sub s0.sp 88 8 80, memRegion_split_sub s0.sp 80 8 72,
      memRegion_split_sub s0.sp 72 8 64, memRegion_split_sub s0.sp 64 8 56,
      memRegion_split_sub s0.sp 56 8 48, memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold wordEncodeSaved wordEncodeHighStable
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

/-- Empty values still allocate one byte for the canonical empty-list output.
The temporary word copy is skipped and its exact dangling pointer is eight. -/
theorem tierCVecU64_encode_empty_enter [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion (s0.sp - 144#64) 144)
      (sepPost (fun sf => sf.sp = s0.sp - 144#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧
        sf.readReg64 .lr = nestedPl14.base + 240#64 ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = 8#64 ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x22 = 1#64 ∧ sf.readReg64 .x23 = 8#64 ∧ sf.readReg64 .x24 = 0#64 ∧
        wordEncodeHighStable s0 sf)
        (wordEncodeSaved (s0.sp - 144#64) s0)) := by
  simp only [Reg.x1, Reg.x2] at hx1 hx2
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 144 48 96, memRegion_split_sub s0.sp 96 8 88,
      memRegion_split_sub s0.sp 88 8 80, memRegion_split_sub s0.sp 80 8 72,
      memRegion_split_sub s0.sp 72 8 64, memRegion_split_sub s0.sp 64 8 56,
      memRegion_split_sub s0.sp 56 8 48, memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold wordEncodeSaved wordEncodeHighStable
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
