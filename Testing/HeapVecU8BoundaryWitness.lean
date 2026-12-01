module

import CaseStudies.AlloyRlp.Testing.StaleHeapVecU8BoundaryWitness

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj Arm64.Process ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs CaseStudies.AlloyRlp.Proofs.BoundaryWitness

/- The finite witness supplies its precondition and execution outright. The
allocator-preserving counterexample has exactly the one allowed premise. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``witness_pre, ``witness_codeLoaded, ``witness_placeable,
      ``witness_steps, ``witness_fault, ``witness_fault_pc, ``witness_not_ok,
      ``witness_allocator_counterexample, ``witness_no_placed_allocator_derivation,
      ``witness_uniform_allocator_counterexample,
      ``witness_no_unrestricted_allocator_derivation] do
    let ci ← getConstInfo name
    liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut allocCount : Nat := 0
        let expectsAlloc := name == ``witness_allocator_counterexample ||
          name == ``witness_no_placed_allocator_derivation ||
          name == ``witness_uniform_allocator_counterexample ||
          name == ``witness_no_unrestricted_allocator_derivation
        for x in xs do
          let decl ← x.fvarId!.getDecl
          let ty ← inferType x
          if ← isProp ty then
            let isAlloc ← forallTelescope ty fun _ body =>
              pure (body.isAppOf ``AllocatorContract)
            unless expectsAlloc && isAlloc && decl.userName == `hAlloc do
              throwError "{name}: unexpected premise {decl.userName}"
            if name == ``witness_allocator_counterexample ||
                name == ``witness_no_placed_allocator_derivation then
              unless ty.isAppOf ``AllocatorContract do
                throwError "{name}: hAlloc must be a single AllocatorContract, not a family"
            allocCount := allocCount + 1
        let expected : Nat := if expectsAlloc then 1 else 0
        unless allocCount == expected do
          throwError "{name}: expected {expected} allocator premises, found {allocCount}"

example : decodeVecU8Result [0xc1, 0x01] =
    { payload := [0x01], length := 1, consumed := 2 } := by decide

example : (runStepsPure 200 witnessStart).status ≠ .OutOfMemory := by
  rw [witness_fault]
  intro h
  cases h

example : ¬ ∃ sf, Steps (alloyRlpHeapMultiLib.blockProgram witnessMpl 12)
    witnessStart sf ∧ sf.status = .OutOfMemory :=
  heap_no_oom_of_terminal witness_steps
    (by rw [witness_fault]; intro h; cases h)
    (by rw [witness_fault]; intro h; cases h)

/- The witness is a context allowed by the reviewed interface laws whenever
the starting interface satisfies them; the allocator bundle is unchanged. -/
example (J : MallocngIface) (hf : MallocngTopFacts J)
    (hAlloc : AllocatorContract J witnessMpl) :
    MallocngTopFacts (witnessContext J).iface ∧
      AllocatorContract (witnessContext J).iface witnessMpl :=
  ⟨sealed_topFacts J hf, sealed_allocatorContract hAlloc⟩

end CaseStudies.AlloyRlp.Testing
