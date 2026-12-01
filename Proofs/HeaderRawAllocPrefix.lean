module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawRuntime

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_marker_target [RlpRawPlaced] (off : BitVec 64) :
    rawPl16.base + off + (rawPl16.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - rawPl16.base - off) =
      rawPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40,0) := by decide
  have ha : rawPl16.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = rawPl40.base := by
    simp [rawPl16, rawPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem raw_malloc_target [RlpRawPlaced] (off : BitVec 64) :
    rawPl16.base + off + (rawPl16.ρ "malloc" - rawPl16.base - off) = rawMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22,0) := by decide
  have ha : rawPl16.ρ "malloc" = rawMpl.base 22 := by
    simp [rawPl16, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem raw_free_target [RlpRawPlaced] (off : BitVec 64) :
    rawPl16.base + off + (rawPl16.ρ "free" - rawPl16.base - off) = rawMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21,0) := by decide
  have ha : rawPl16.ρ "free" = rawMpl.base 21 := by
    simp [rawPl16, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem raw_memcpy_target [RlpRawPlaced] (off : BitVec 64) :
    rawPl16.base + off + (rawPl16.ρ "memcpy" - rawPl16.base - off) = rawMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19,0) := by decide
  have ha : rawPl16.ρ "memcpy" = rawMpl.base 19 := by
    simp [rawPl16, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Registers unchanged by the first allocation-request paths. -/
def rawFirstRequestStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  sf.readReg64 .x29 = s0.readReg64 .x29 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
  MallocngProcPreserved s0 sf

/-- Small-count temporary allocation, including the real compiler marker. -/
theorem raw_first_request_small [RlpRawPlaced] (s0 : State) (count : Nat)
    (hc : 0 < count ∧ count ≤ 32)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hpc : s0.pc = rawPl16.base + 900#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (rawMpl.base 22) s0 emp
      (sepPost (fun sf => rawFirstRequestStable s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (16 * count) ∧
        sf.readReg64 .x20 = s0.readReg64 .x0 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (16 * count) ∧
        sf.readReg64 .x24 = s0.readReg64 .x1 ∧ sf.readReg64 .x25 = s0.readReg64 .x2 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .lr = rawPl16.base + 940#64) emp) := by
  have hcmp : (33#64).ule (BitVec.ofNat 64 count) = false := by bv_arith
  have hnz : BitVec.ofNat 64 count ≠ 0#64 := by bv_arith
  have hshift : BitVec.ofNat 64 count <<< 4 = BitVec.ofNat 64 (16 * count) := by bv_arith
  wp_cut_codeLoaded
  iterate 8 wp_step
  wp_call_block raw_marker_ok ()
  iterate 2 wp_step
  unfold rawFirstRequestStable MallocngProcPreserved
  wp_done

/-- Above 32 items, capacity and overflow guards are proved before the real
first malloc; the output pointer is saved in the owned stack cell. -/
theorem raw_first_request_large [RlpRawPlaced] (s0 : State) (count : Nat)
    (hc : 33 ≤ count) (hb : 16 * count < 2^63)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hpc : s0.pc = rawPl16.base + 900#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (rawMpl.base 22) s0
      (memRegion (s0.sp + 8#64) 8)
      (sepPost (fun sf => rawFirstRequestStable s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (16 * count) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (16 * count) ∧
        sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x1 ∧ sf.readReg64 .x27 = s0.readReg64 .x0 ∧
        sf.readReg64 .lr = rawPl16.base + 1208#64)
        ((s0.sp + 8#64) ↦₆₄ s0.readReg64 .x2)) := by
  have hcmp : (33#64).ule (BitVec.ofNat 64 count) = true := by bv_arith
  have hshift : BitVec.ofNat 64 count <<< 4 = BitVec.ofNat 64 (16 * count) := by bv_arith
  have hhigh : BitVec.ofNat 64 count >>> 60 = 0#64 := by bv_arith
  have hmax : (0x7ffffffffffffff8#64).ult (BitVec.ofNat 64 (16 * count)) = false := by bv_arith
  wp_cut_codeLoaded
  iterate 13 wp_step
  wp_call_block raw_marker_ok ()
  iterate 2 wp_step
  unfold rawFirstRequestStable MallocngProcPreserved
  wp_done

/-- Common exact output-array request. The positive 16-byte element count
excludes both the empty-output and posix_memalign branches. -/
theorem raw_output_request [RlpRawPlaced] (s0 : State) (count : Nat)
    (hc : 0 < count) (hb : 16 * count < 2^63)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 count)
    (hpc : s0.pc = rawPl16.base + 984#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (rawMpl.base 22) s0 emp
      (sepPost (fun sf => rawFirstRequestStable s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (16 * count) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (16 * count) ∧
        sf.readReg64 .x25 = s0.readReg64 .x0 ∧
        sf.readReg64 .x26 = s0.readReg64 .x1 ∧ sf.readReg64 .x27 = s0.readReg64 .x2 ∧
        sf.readReg64 .lr = rawPl16.base + 1596#64) emp) := by
  have hnz : BitVec.ofNat 64 count ≠ 0#64 := by bv_arith
  have hshift : BitVec.ofNat 64 count <<< 4 = BitVec.ofNat 64 (16 * count) := by bv_arith
  have hmax : (BitVec.ofNat 64 (16 * count)).ule 0x7ffffffffffffff8#64 = true := by bv_arith
  have hseven : (7#64).ult (BitVec.ofNat 64 (16 * count)) = true := by bv_arith
  wp_cut_codeLoaded
  iterate 9 wp_step
  wp_call_block raw_marker_ok ()
  iterate 4 wp_step
  unfold rawFirstRequestStable MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
