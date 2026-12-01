module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Concrete

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

/- Pin the allocator premise and reject a hidden machine/bridge assumption in
all-input composition and its placement-generic theorem. In particular the interface is
specialized in the conclusion, rather than assumed equal by a new hypothesis. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``heapVecU8_concrete_success, ``heapVecU8_concrete_error,
      ``heapVecU8_concrete_placed, ``heapVecU8_concrete] do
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
          if name == ``heapVecU8_concrete_placed || name == ``heapVecU8_concrete then
            if ← isProp ty then
              unless isAlloc do
                throwError "{name}: extra proposition premise {decl.userName}"
        unless allocCount == 1 do
          throwError "{name}: expected one allocator premise, found {allocCount}"

/- The stronger internal arithmetic bound follows solely from the reviewed
request ceiling; it is not an extra wire-format or resource restriction. -/
example (h : HeapContext) (n : Nat) (s : State) (hf : HeapResourcesFit h n s) :
    n < 2^59 := heap_request_length_bound n hf.1

end CaseStudies.AlloyRlp.Testing
