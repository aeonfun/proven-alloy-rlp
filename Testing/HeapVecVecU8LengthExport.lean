module

import CaseStudies.AlloyRlp.Theorems

namespace CaseStudies.AlloyRlp.Testing
open Arm64.Obj

/- Importing only the public theorem collection exposes the exact reviewed
contract at the real interface for arbitrary bytes and initial records. -/
example (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) (values : List (List UInt8)) (ptrs : List (BitVec 64)) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { ctx with iface := mallocngIface } values ptrs [] true) :=
  lengthVecVecU8_correct ctx hAlloc values ptrs

/- Reject any extra proposition premise, input restriction or interface law,
including one hidden inside the placement-indexed allocator premise. -/
open Lean Meta Elab Command in
run_cmd do
  let ci ← getConstInfo ``lengthVecVecU8_correct
  liftTermElabM do
    forallTelescopeReducing ci.type fun xs _ => do
      unless xs.size == 4 do
        throwError "lengthVecVecU8_correct: expected context, hAlloc, values and ptrs only"
      let mut allocCount : Nat := 0
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let ty ← inferType x
        if ← isProp ty then
          unless decl.userName == `hAlloc do
            throwError "lengthVecVecU8_correct: extra proposition premise {decl.userName}"
          forallTelescope ty fun placements body => do
            unless placements.size == 2 && body.isAppOf ``AllocatorContract &&
                body.getAppArgs.size == 2 do
              throwError "lengthVecVecU8_correct: expected one placement binder and exactly one Placeable guard before the allocator bundle"
            unless (← inferType placements[0]!).isConstOf ``Arm64.Obj.MultiPlacement do
              throwError "lengthVecVecU8_correct: allocator binder must be a MultiPlacement"
            let guardTy ← inferType placements[1]!
            unless guardTy == mkApp2 (mkConst ``Arm64.Obj.MultiPlacedLib.Placeable)
                (mkConst ``alloyRlpTierCHeapMultiLib) placements[0]! do
              throwError "lengthVecVecU8_correct: allocator guard must be alloyRlpTierCHeapMultiLib.Placeable of the bound placement"
            unless body.getAppArgs[0]!.isConstOf ``mallocngIface do
              throwError "lengthVecVecU8_correct: allocator interface must be mallocngIface"
            unless body.getAppArgs[1]! == mkApp (mkConst ``rawAllocatorHeapPlacement) placements[0]! do
              throwError "lengthVecVecU8_correct: allocator placement must be rawAllocatorHeapPlacement of the bound placement"
          allocCount := allocCount + 1
      unless allocCount == 1 do
        throwError "lengthVecVecU8_correct: expected exactly one hAlloc premise"

end CaseStudies.AlloyRlp.Testing
