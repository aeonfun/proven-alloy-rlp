module

import CaseStudies.AlloyRlp.Theorems

namespace CaseStudies.AlloyRlp.Testing
open Arm64.Obj

/- Importing only the public theorem collection exposes the exact reviewed
contract at the real interface for every u64 and initial record. -/
example (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (value : BitVec 64) (initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_encode_u64_vec"
      (fun mpl => heapNoOomCallSpec mpl { ctx with iface := mallocngIface }
        (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat)) :=
  encodeU64Vec_correct ctx hAlloc value initial

/- Reject any extra proposition premise, input restriction or interface law,
including one hidden inside the placement-indexed allocator premise. -/
open Lean Meta Elab Command in
run_cmd do
  let ci ← getConstInfo ``encodeU64Vec_correct
  liftTermElabM do
    forallTelescopeReducing ci.type fun xs _ => do
      unless xs.size == 4 do
        throwError "encodeU64Vec_correct: expected context, hAlloc, value and initial only"
      let mut allocCount : Nat := 0
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let ty ← inferType x
        if ← isProp ty then
          unless decl.userName == `hAlloc do
            throwError "encodeU64Vec_correct: extra proposition premise {decl.userName}"
          forallTelescope ty fun placements body => do
            unless placements.size == 2 && body.isAppOf ``AllocatorContract &&
                body.getAppArgs.size == 2 do
              throwError "encodeU64Vec_correct: expected one placement binder and exactly one Placeable guard before the allocator bundle"
            unless (← inferType placements[0]!).isConstOf ``Arm64.Obj.MultiPlacement do
              throwError "encodeU64Vec_correct: allocator binder must be a MultiPlacement"
            let guardTy ← inferType placements[1]!
            unless guardTy == mkApp2 (mkConst ``Arm64.Obj.MultiPlacedLib.Placeable)
                (mkConst ``alloyRlpHeapMultiLib) placements[0]! do
              throwError "encodeU64Vec_correct: allocator guard must be alloyRlpHeapMultiLib.Placeable of the bound placement"
            unless body.getAppArgs[0]!.isConstOf ``mallocngIface do
              throwError "encodeU64Vec_correct: allocator interface must be mallocngIface"
            unless body.getAppArgs[1]! == placements[0]! do
              throwError "encodeU64Vec_correct: allocator placement must be the bound placement"
          allocCount := allocCount + 1
      unless allocCount == 1 do
        throwError "encodeU64Vec_correct: expected exactly one hAlloc premise"

end CaseStudies.AlloyRlp.Testing
