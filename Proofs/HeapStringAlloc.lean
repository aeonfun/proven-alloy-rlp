module

public import CaseStudies.AlloyRlp.Proofs.HeapStringPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocShims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem heapString_malloc_address [RlpHeapPlaced] :
    heapPl10.ρ "malloc" = heapMpl.base 44 := by
  have hl : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
  simp [heapPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem heapString_marker_address [RlpHeapPlaced] :
    heapPl10.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = heapPl63.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpHeapMultiLib.blocks = some (63, 0) := by decide
  simp [heapPl10, heapPl63, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem heapString_malloc_pc [RlpHeapPlaced] :
    heapPl10.base + 132#64 + (heapMpl.base 44 - heapPl10.base - 132#64) = heapMpl.base 44 := by
  bv_lin

/-- From the successful Result discriminant to the actual stock malloc entry.
The signed-size panic is excluded by the supplied arithmetic bound, which
`heapString_payload_request` derives from the reviewed resources. The compiler
marker is the proved real BL/RET block, with no hook or override. -/
theorem heapString_to_malloc [RlpHeapPlaced] (s0 : State) (source : BitVec 64) (size : Nat)
    (hsize : 0 < size ∧ size < 2^63)
    (hpc : s0.pc = heapPl10.base + 108#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC10.rebase heapPl10.base (fun _ => none)) (heapMpl.base 44) s0
      (((s0.sp + 32#64) ↦₆₄ source) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 size))
      (sepPost (fun sf =>
        sf.sp = s0.sp ∧ sf.readReg64 .lr = heapPl10.base + 136#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 size ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 size ∧ sf.readReg64 .x23 = source ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm)
        (((s0.sp + 32#64) ↦₆₄ source) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 size))) := by
  have hbit : (BitVec.ofNat 64 size).getLsbD 63 = false := by
    rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
    exact decide_eq_false (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hne : BitVec.ofNat 64 size ≠ 0#64 := by bv_arith
  have hmarker := MultiPlacedLib.subroutine_ok_of_block (j := 63) (by decide)
    heapVecU8_alloc_marker_ok
    (P := heapPC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl63.base) hcl
  wp_steps
  apply SepWP.done
  · simp only [arm64_norm]; bv_lin
  · wp_norm_lhs
  intro hcl_marker
  wp_call hmarker ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
