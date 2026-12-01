module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorError
import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCalleeShapes

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The cleanup compositions consume one real allocator contract, rather than
assuming successful free, LR preservation or a decoder-level callee hook. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``heapVecU8_cleanup_free, ``heapVecU8_cleanup_free_return,
      ``heapVecU8_item_error_free_return] do
    let ci ← getConstInfo name
    liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut count : Nat := 0
        for x in xs do
          let ty ← inferType x
          if ty.isAppOf ``AllocatorContract then
            let decl ← x.fvarId!.getDecl
            unless decl.userName == `hAlloc do
              throwError "{name}: allocator premise is not named hAlloc"
            count := count + 1
          for forbidden in [``heapU8FreeCallee, ``heapU8MallocCallee,
              ``heapU8ReallocCallee] do
            if ty.isAppOf forbidden then
              throwError "{name}: unexpected callee-shape premise {forbidden}"
        unless count == 1 do
          throwError "{name}: expected one hAlloc, found {count}"

/-- Cleanup retains the error table, including the noncanonical and overflow
codes, and every possible error return clears the owned vector record. -/
example (index : Nat) (hi : index < 10) : heapU8ErrorCode index ≠ 0 :=
  heapU8ErrorCode_nonzero index hi

example : (List.range 10).map heapU8ErrorCode = [6, 3, 1, 2, 4, 7, 8, 9, 10, 11] := by
  decide

end CaseStudies.AlloyRlp.Testing
