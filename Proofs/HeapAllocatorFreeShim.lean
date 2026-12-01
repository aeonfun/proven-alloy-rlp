module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorShims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-! ## The `free` C-ABI allocation trampoline

`heapVecU8_cleanup_request`, `heapVecU8_free_request` and the error-cleanup
paths stop exactly at `heapMpl.base 43`, the one-word `free` trampoline that
alloy-rlp's wrapper exports. This module carries it across to the real stock
`__libc_free` entry, completing the set of three trampolines the decoder needs
(`malloc` 44, `realloc` 52, `free` 43).

As for the other two, no allocator postcondition, successful-free premise,
ownership fact or hook is used: the theorem only establishes the program
counter, register set and memory that the trampoline statement implies. -/

gen_block_fetches heap 43 alloyRlpHeapMultiLib RlpHeapPlaced 1 rebase rho sub [0 → 0]

def heapAllocatorFreeCharSyms := sym_chars_of% heapProg43
theorem heapAllocatorFreeSyms_eq :
    heapLib43.text.symbols = toStringSymbols heapAllocatorFreeCharSyms := rfl
theorem heapAllocatorFreeSyms_fresh :
    allFreshCharSymbols heapAllocatorFreeCharSyms = true := by decide
gen_placed_fnOffs heapPC43 heapLib43 heapAllocatorFreeCharSyms
  heapAllocatorFreeSyms_eq heapAllocatorFreeSyms_fresh

/-- The `free` export starts at block `43`, offset `0`, and its only relocation is the branch to
the stock allocator, so no extern hook intervenes. -/
@[simp, arm64_norm, wp_norm] theorem heapAllocator_free_shim_target [RlpHeapPlaced] :
    heapPl43.ρ "__libc_free" = heapMpl.base 46 := by
  have hl : lookupBlockSym "__libc_free" alloyRlpHeapMultiLib.blocks = some (46, 0) := by
    decide
  simp [heapPl43, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

/-- The extracted `free` trampoline is a single unconditional branch (`b`, opcode `0x14000000`),
not a `bl`, so the caller's return address passes straight through to the stock allocator. -/
theorem heapAllocator_free_shim_is_b :
    (heapLib43.text.wordAt 0 &&& 0xfc000000#32) = 0x14000000#32 := by
  decide

/-- Executing the entire `free` trampoline from its entry reaches the real stock
`__libc_free` entry. Only the program counter changes: memory, `brk`, physical availability and
every register (notably `LR`, `X0` and the callee-saved set) are untouched. -/
theorem heapAllocator_free_shim_to_impl [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl43.base) (hrun : s0.status = .Running) :
    SepWP (heapPC43.rebase heapPl43.base (fun _ => none)) (heapMpl.base 46) s0
      emp
      (sepPost (fun sf => sf.pc = heapMpl.base 46 ∧ sf.status = .Running) emp) := by
  wp_steps
  apply SepWP.done
  · simp only [State.pc_setPC]; bv_arith
  · rw [State.status_setPC]; exact hrun
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [State.pc_setPC]; bv_arith
    · rw [State.status_setPC]; exact hrun
    · exact Entails.refl emp

end CaseStudies.AlloyRlp.Proofs
