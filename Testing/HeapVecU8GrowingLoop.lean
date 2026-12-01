module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderModel

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The loop and its allocating branches have one allocator premise, with
no abstract decoder, growth, termination or callee-success hypothesis. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``heapVecU8_item_malloc_push, ``heapVecU8_item_realloc_push,
      ``heapVecU8_allocated_step, ``heapVecU8_growing_loop, ``heapVecU8_growing_prefix,
      ``heapVecU8_initial_growing_prefix, ``heapVecU8_loop_error_return,
      ``heapVecU8_initial_growing_error, ``heapVecU8_initial_growing_success,
      ``heapVecU8_header_growing_success, ``heapVecU8_header_growing_error] do
    let ci ← getConstInfo name
    liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut count : Nat := 0
        for x in xs do
          let ty ← inferType x
          if ty.isAppOf ``SepWP || ty.isAppOf ``subroutine_ok then
            throwError "{name}: unexpected abstract machine/callee-success premise"
          if (← inferType x).isAppOf ``AllocatorContract then
            unless (← x.fvarId!.getDecl).userName == `hAlloc do
              throwError "{name}: allocator premise must be named hAlloc"
            count := count + 1
        unless count == 1 do
          throwError "{name}: expected one allocator premise, found {count}"

/- Pin the reachable-entry requirement. Neither an arbitrary OOM state nor
an OOM condition indexed by the export entry suffices. -/
example (mpl : MultiPlacement) (J : MallocngIface) (γ : GhostName)
    (tp brkStart : BitVec 64) (request : Nat) (budget : MallocngBudget)
    (ivsInit : List (BitVec 64 × Nat)) (s0 sf : State) :
    HeapU8GrowthOom mpl J γ tp brkStart request budget ivsInit s0 sf ↔
      ∃ sc : State,
        Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
        sc.status = .Running ∧
        ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
          (sc.pc = mpl.base 52 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
        MallocngOomCond Syscall.standard request budget.peakCount sc sf ∧
        ∃ ivs, sc.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs mpl)
          tp brkStart budget ivs sc ∧
          MallocngNoOrphanMappings ivsInit ivs s0.mem sc.mem := Iff.rfl

example {mpl : MultiPlacement} {h : HeapContext} {n request : Nat}
    {budget : MallocngBudget} {ivsInit : List (BitVec 64 × Nat)} {s0 sf : State}
    (hr : request ≤ heapMaxRequest n + MaxAlignedAllocAlign)
    (hp : budget.peakCount ≤ heapPeakCount h) (hc : budget.peakCost ≤ heapPeakCost h n)
    (ho : HeapU8GrowthOom mpl h.iface h.γ h.tp h.brkStart request budget ivsInit s0 sf) :
    HeapAllocatorTerminalOom mpl h n s0 sf ivsInit := heapU8GrowthOom_export hr hp hc ho

/- The ninth successful item crosses the first realloc boundary. The later
Besu-style malformed child must still clear the observable result completely. -/
example : decodeVecU8Result [201, 1, 2, 3, 4, 5, 6, 7, 8, 9] =
    ⟨[1, 2, 3, 4, 5, 6, 7, 8, 9], 9, 10, 0⟩ := by decide

example : decodeVecU8Result [203, 1, 2, 3, 4, 5, 6, 7, 8, 9, 129, 1] =
    { error := 2 } := by decide

end CaseStudies.AlloyRlp.Testing
