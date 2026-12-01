module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading
public import ProofLib.Invariant

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib VerifiedLibraries

/-! A relocation-range obstruction to deriving entry correctness from loading
alone. This is an actual stock `free` program at the reviewed sparse view.
It is not a countermodel to the complete allocator contract: no heap environment
is constructed here. It shows why a loading-only port cannot recover the
relocation validity used by every upstream entry proof. -/

/-- Distinct page-spaced extracted bases, except that `__libc_free` is moved
256 MiB from its public trampoline. Data symbols use distinct regions, so the
allocator startup environment can be initialized. All extraction flags are disabled. -/
def freeOutOfRangePlacement : MultiPlacement where
  base i := if i = 46 then BitVec.ofNat 64 (0x10000 + 4096 * 43 + 0x10000000)
    else BitVec.ofNat 64 (0x10000 + 4096 * i)
  ρ s :=
    if s = "__malloc_size_classes" then 0x1000000#64
    else if s = "debruijn32.4681 [musl_heap]" then 0x1001000#64
    else if s = "med_cnt_tab [musl_heap]" then 0x1002000#64
    else if s = "small_cnt_tab [musl_heap]" then 0x1003000#64
    else if s = "debruijn32.5048 [musl_heap]" then 0x1004000#64
    else if s = "__malloc_context" then 0x1005000#64
    else if s = "__malloc_lock" then 0x1006000#64
    else if s = "__malloc_replaced" then 0x1007000#64
    else if s = "__aligned_alloc_replaced" then 0x1008000#64
    else if s = "__libc" then 0x1009000#64
    else 0#64

def freeOutOfRangeProgram : Program :=
  mallocngLib.blockProgram (heapAllocatorSparsePlacement freeOutOfRangePlacement) 3

theorem freeOutOfRange_bases :
    freeOutOfRangeProgram.base = 0x3b000#64 ∧
    (heapAllocatorSparsePlacement freeOutOfRangePlacement).base 6 = 0x1003b000#64 := by
  decide +kernel

/-- The real branch relocation truncates the displacement to zero. -/
theorem freeOutOfRange_code : freeOutOfRangeProgram.code = [0#8, 0#8, 0#8, 20#8] := by
  decide +kernel

theorem freeOutOfRange_fetch :
    freeOutOfRangeProgram.fetch 0x3b000#64 = decode 0x14000000#32 := by
  decide +kernel

theorem freeOutOfRange_not_in_range :
    ¬ BranchInRange freeOutOfRangeProgram.base
      ((heapAllocatorSparsePlacement freeOutOfRangePlacement).base 6) := by
  unfold BranchInRange
  decide +kernel

/-- Loading the real patched trampoline is perfectly possible even though its
branch cannot reach the resolved implementation address. -/
theorem freeOutOfRange_loadable :
    ∃ m : Memory, freeOutOfRangeProgram.CodeLoaded m := by
  refine ⟨freeOutOfRangeProgram.loadCode Memory.empty, ?_⟩
  apply Program.codeLoaded_loadCode
  · rw [freeOutOfRange_bases.1]; decide
  · rw [freeOutOfRange_bases.1, freeOutOfRange_code]; decide

/-- An explicit failure of the proposed inference from code loading to the
range condition of the public free trampoline. -/
theorem freeOutOfRange_loading_does_not_imply_range :
    ¬ (∀ m : Memory, freeOutOfRangeProgram.CodeLoaded m →
      BranchInRange freeOutOfRangeProgram.base
        ((heapAllocatorSparsePlacement freeOutOfRangePlacement).base 6)) := by
  intro h
  obtain ⟨m, hm⟩ := freeOutOfRange_loadable
  exact freeOutOfRange_not_in_range (h m hm)

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
