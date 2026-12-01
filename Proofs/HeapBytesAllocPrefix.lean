module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem heapBytes_marker_address [RlpHeapPlaced] :
    heapPl9.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = heapPl63.base := by
  have h : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpHeapMultiLib.blocks = some (63, 0) := by decide
  simp [heapPl9, heapPl63, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytes_malloc_address [RlpHeapPlaced] :
    heapPl9.ρ "malloc" = heapMpl.base 44 := by
  have h : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
  simp [heapPl9, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytes_marker_call [RlpHeapPlaced] :
    heapPl9.base + 60#64 + (heapPl63.base - heapPl9.base - 60#64) = heapPl63.base := by bv_lin

@[simp, arm64_norm, wp_norm] theorem heapBytes_malloc_call_address [RlpHeapPlaced] :
    heapPl9.base + 68#64 + (heapMpl.base 44 - heapPl9.base - 68#64) = heapMpl.base 44 := by bv_lin

/-- Execute the real allocation marker and BL malloc. This stops at the
actual stock malloc entry, preserving the caller's complete memory frame. -/
theorem heapBytes_pure_malloc_request [RlpHeapPlaced] (s0 : State) (n : BitVec 64)
    (hpc : s0.pc = heapPl9.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = n) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapMpl.base 44) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 = n ∧ sf.sp = s0.sp ∧
        sf.readReg64 .lr = heapPl9.base + 72#64 ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf) emp) := by
  wp_cut_codeLoaded
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  have hcross := MultiPlacedLib.subroutine_ok_of_block_hooks (j := 63) (by decide)
    heapVecU8_pure_alloc_marker_ok
    (P := heapPurePC9.rebase heapPl9.base (fun _ => none))
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC9.rebase heapPl9.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)
  wp_call hcross ()
  subst sf
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done

/-- The request setup runs under the real standard handler and preserves all
VM resources. No successful allocation, null-return exclusion, or allocator
outcome is assumed at this cutpoint. -/
theorem heapBytes_malloc_request [RlpHeapPlaced] (s0 : State) (n : BitVec 64)
    (hpc : s0.pc = heapPl9.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = n) :
    SepWP (heapPC9.rebase heapPl9.base (fun _ => none)) (heapMpl.base 44) s0 emp
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.readReg64 .x0 = n ∧ sf.sp = s0.sp ∧
          sf.readReg64 .lr = heapPl9.base + 72#64 ∧ CalleeSavedPreserved s0 sf ∧
          MallocngProcPreserved s0 sf) emp sf Q) := by
  exact SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapBytes_pure_malloc_request s0 n hpc hrun hsp hcl hx20)

end CaseStudies.AlloyRlp.Proofs
