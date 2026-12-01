module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Sparse
import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseTag

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Pin one named allocator premise and reject interface laws, environment
bridges, machine/callee WPs or decoding restrictions on all-input results. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``heapVecU8_sparse_success, ``heapVecU8_sparse_error,
      ``heapVecU8_sparse_placed, ``heapVecU8_sparse] do
    let ci ← getConstInfo name
    liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut allocCount : Nat := 0
        for x in xs do
          let decl ← x.fvarId!.getDecl
          let ty ← inferType x
          if ty.isAppOf ``SepWP || ty.isAppOf ``subroutine_ok then
            throwError "{name}: unexpected abstract machine premise {decl.userName}"
          let isAlloc ← forallTelescope ty fun _ body => pure (body.isAppOf ``AllocatorContract)
          if isAlloc then
            unless decl.userName == `hAlloc do
              throwError "{name}: allocator premise must be named hAlloc"
            allocCount := allocCount + 1
          if name == ``heapVecU8_sparse_placed || name == ``heapVecU8_sparse then
            if ← isProp ty then
              unless isAlloc do
                throwError "{name}: extra proposition premise {decl.userName}"
        unless allocCount == 1 do
          throwError "{name}: expected one allocator premise, found {allocCount}"

/- The auxiliary context retains the original block predicate and ghost name,
so returning a token of some other interface cannot satisfy its output. -/
example (mpl : MultiPlacement) (h : HeapContext) :
    (heapSparseContext mpl h).iface.Block = h.iface.Block := rfl

example (mpl : MultiPlacement) (h : HeapContext) :
    (heapSparseContext mpl h).γ = h.γ := rfl

/- All abnormal-outcome fields agree with the reviewed specification. -/
example (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) :
    (heapCallSpec mpl (heapSparseContext mpl h) args bytes initial width result).onOom =
      (heapCallSpec mpl h args bytes initial width result).onOom := rfl

example (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) :
    (heapCallSpec mpl (heapSparseContext mpl h) args bytes initial width result).onPanic =
      (heapCallSpec mpl h args bytes initial width result).onPanic := rfl

example (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) :
    (heapCallSpec mpl (heapSparseContext mpl h) args bytes initial width result).onExit =
      (heapCallSpec mpl h args bytes initial width result).onExit := rfl

/- Guard against claiming that sparse-context success solves the reviewed
arbitrary-interface target: the existing checked tagged-interface obstruction
applies exactly to the auxiliary environment introduced here. -/
example (J : MallocngIface) (mpl : MultiPlacement)
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) (R : SepProp)
    (hm : s.mem ⊨ MallocngEnv J γ (heapMallocngAddrs mpl) tp brkStart b ivs s ∗ R) :
    let h : HeapContext :=
      { iface := baseTaggedIface J
        γ := γ * 2^64 + (heapMallocngAddrs mpl).base.toNat
        tp := tp, brkStart := brkStart, budget := b, dynamicIvs := ivs, staticIvs := [] }
    ¬ (MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s ⊢
      MallocngEnv (heapSparseContext mpl h).iface h.γ (heapMallocngAddrs mpl)
        tp brkStart b ivs s) := by
  dsimp only
  rw [heapSparseContext_env]
  exact baseTagged_heap_no_forward_bridge J mpl hp γ tp brkStart b ivs s R hm

end CaseStudies.AlloyRlp.Testing
