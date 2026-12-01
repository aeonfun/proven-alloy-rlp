module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorLock

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-! ## The C-ABI allocation trampolines

`malloc` and `realloc` are exported as one-instruction trampolines that branch to the stock musl
`__libc_malloc_impl` / `__libc_realloc`. `heapVecU8_finish_to_malloc` and
`heapVecU8_finish_to_realloc` stop exactly at those trampoline entries, so this module carries
them across to the real allocator functions.

No allocator postcondition, successful-allocation premise or ownership fact is used: each
theorem only establishes the program counter, register set and memory that the trampoline
statement implies. -/

gen_block_fetches heap 44 alloyRlpHeapMultiLib RlpHeapPlaced 1 rebase rho sub [0 → 0]
gen_block_fetches heap 52 alloyRlpHeapMultiLib RlpHeapPlaced 1 rebase rho sub [0 → 0]

def heapAllocatorShimCharSyms44 := sym_chars_of% heapProg44
theorem heapAllocatorShimSyms44_eq :
    heapLib44.text.symbols = toStringSymbols heapAllocatorShimCharSyms44 := rfl
theorem heapAllocatorShimSyms44_fresh :
    allFreshCharSymbols heapAllocatorShimCharSyms44 = true := by decide
gen_placed_fnOffs heapPC44 heapLib44 heapAllocatorShimCharSyms44
  heapAllocatorShimSyms44_eq heapAllocatorShimSyms44_fresh

def heapAllocatorShimCharSyms52 := sym_chars_of% heapProg52
theorem heapAllocatorShimSyms52_eq :
    heapLib52.text.symbols = toStringSymbols heapAllocatorShimCharSyms52 := rfl
theorem heapAllocatorShimSyms52_fresh :
    allFreshCharSymbols heapAllocatorShimCharSyms52 = true := by decide
gen_placed_fnOffs heapPC52 heapLib52 heapAllocatorShimCharSyms52
  heapAllocatorShimSyms52_eq heapAllocatorShimSyms52_fresh

/-- The `malloc` export starts at block `44`, offset `0`, and its only relocation is the branch
to the stock allocator, so no extern hook intervenes. -/
@[simp, arm64_norm, wp_norm] theorem heapAllocator_malloc_shim_target [RlpHeapPlaced] :
    heapPl44.ρ "__libc_malloc_impl" = heapMpl.base 49 := by
  have hl : lookupBlockSym "__libc_malloc_impl" alloyRlpHeapMultiLib.blocks = some (49, 0) := by
    decide
  simp [heapPl44, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

/-- The `realloc` export starts at block `52`, offset `0`, and branches to `__libc_realloc`. -/
@[simp, arm64_norm, wp_norm] theorem heapAllocator_realloc_shim_target [RlpHeapPlaced] :
    heapPl52.ρ "__libc_realloc" = heapMpl.base 53 := by
  have hl : lookupBlockSym "__libc_realloc" alloyRlpHeapMultiLib.blocks = some (53, 0) := by
    decide
  simp [heapPl52, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

/-- Executing the entire `malloc` trampoline from its entry reaches the real stock
`__libc_malloc_impl` entry. Only the program counter changes: memory, `brk`, physical
availability and every register (notably `LR`, `X0` and the callee-saved set) are untouched. -/
theorem heapAllocator_malloc_shim_to_impl [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl44.base) (hrun : s0.status = .Running) :
    SepWP (heapPC44.rebase heapPl44.base (fun _ => none)) (heapMpl.base 49) s0
      emp
      (sepPost (fun sf => sf.pc = heapMpl.base 49 ∧ sf.status = .Running) emp) := by
  wp_steps
  apply SepWP.done
  · simp only [State.pc_setPC]; bv_arith
  · rw [State.status_setPC]; exact hrun
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [State.pc_setPC]; bv_arith
    · rw [State.status_setPC]; exact hrun
    · exact Entails.refl emp

/-- Executing the entire `realloc` trampoline from its entry reaches the real stock
`__libc_realloc` entry, again changing only the program counter. -/
theorem heapAllocator_realloc_shim_to_impl [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl52.base) (hrun : s0.status = .Running) :
    SepWP (heapPC52.rebase heapPl52.base (fun _ => none)) (heapMpl.base 53) s0
      emp
      (sepPost (fun sf => sf.pc = heapMpl.base 53 ∧ sf.status = .Running) emp) := by
  wp_steps
  apply SepWP.done
  · simp only [State.pc_setPC]; bv_arith
  · rw [State.status_setPC]; exact hrun
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [State.pc_setPC]; bv_arith
    · rw [State.status_setPC]; exact hrun
    · exact Entails.refl emp

end CaseStudies.AlloyRlp.Proofs
