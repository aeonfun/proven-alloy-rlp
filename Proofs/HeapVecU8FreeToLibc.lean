module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorEntryClosure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

/-! ## The `free` trampoline in exact-state form

`heapVecU8_free_request` and `heapVecU8_cleanup_request` stop at `heapMpl.base 43`, the one-word
`free` export, and `HeapAllocatorFreeShim` carries that trampoline to `__libc_free` (block 46).

For a caller that wants to keep its whole frame (the decoder keeps `x0`, `lr`, `x19` and its saved
stack across the call), the useful form of that transport is "the state is unchanged except the
program counter". This module states and proves exactly that, so composing it with the decoder's
existing cleanup cutpoints needs no per-register reasoning: the entire pre-state is recovered.

Nothing about `free`'s behaviour is assumed. The postcondition mentions only the PC and status; the
obligation at the real `__libc_free` entry stays explicit. -/

/-- Block 43 is the `free` trampoline: four bytes, one unconditional branch, and the branch's only
relocation is the internal `__libc_free` reference, so no hook intervenes. -/
theorem heapFreeShim_block_shape :
    (43 : Nat) < alloyRlpHeapMultiLib.blocks.length ∧
      (alloyRlpHeapMultiLib.blockLib 43).text.code.length = 4 ∧
      (alloyRlpHeapMultiLib.blockLib 43).text.relocs.length = 1 := by
  refine ⟨by decide, ?_, by decide⟩
  change (alloyRlpHeapMultiLib.blocks[43]'(by decide)).code.length = 4
  decide

/-- Executing the `free` trampoline from any running state at its entry reaches the stock
`__libc_free` entry with **exactly** the same state except the program counter.

This is the frame-preserving form of `heapAllocator_free_shim_to_impl`: a caller composing it keeps
every register, its stack frame and all memory without per-register proofs. -/
theorem heapAllocator_free_shim_state [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl43.base) (hrun : s0.status = .Running) :
    SepWP (heapPC43.rebase heapPl43.base (fun _ => none))
      (heapPl43.base + (heapMpl.base 46 - heapPl43.base)) s0
      emp
      (sepPost (fun sf =>
        sf = s0.setPC (heapPl43.base + (heapMpl.base 46 - heapPl43.base)) ∧
          sf.status = .Running) emp) := by
  wp_steps
  refine SepWP.done rfl hrun ⟨⟨rfl, hrun⟩, Entails.refl emp⟩

/-- The decoder's free call site reaches the trampoline entry with the caller's exact registers
(`x0` = the allocation pointer, `lr` = the resume address, `x19` preserved) and its cleanup
invariant. This is the cutpoint `heapAllocator_free_shim_state` starts from. -/
theorem heapVecU8_free_request_cutpoint [RlpHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity : Nat)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hpc : s0.pc = heapPl12.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl43.base) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = heapPl12.base + 724#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))) :=
  heapVecU8_free_request s0 data capacity hp hc hpc hrun hsp

end CaseStudies.AlloyRlp.Proofs
