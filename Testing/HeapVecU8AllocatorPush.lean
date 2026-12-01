module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPush

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Both complete growth-and-push paths consume exactly one named hAlloc.
The pending store itself is an allocation-free machine proof, not a hook. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``heapVecU8_growCall_malloc_push, ``heapVecU8_growCall_realloc_push] do
    let ci ← getConstInfo name
    liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut count : Nat := 0
        for x in xs do
          if (← inferType x).isAppOf ``AllocatorContract then
            let decl ← x.fvarId!.getDecl
            unless decl.userName == `hAlloc do
              throwError "{name}: allocator premise is not named hAlloc"
            count := count + 1
        unless count == 1 do
          throwError "{name}: expected exactly one AllocatorContract premise, found {count}"

/-- A full initialized old prefix fits together with the pending byte after
every positive geometric growth, including the minimum-capacity branch. -/
example (capacity : Nat) (bs : List (BitVec 8)) (pending : BitVec 8)
    (hp : 0 < capacity) (hl : bs.length = capacity) :
    bs.take (max (2 * capacity) 8) = bs ∧
      (bs ++ [pending]).length ≤ max (2 * capacity) 8 := by
  constructor
  · exact List.take_of_length_le (by omega)
  · simp only [List.length_append, List.length_singleton]
    omega

end CaseStudies.AlloyRlp.Testing
