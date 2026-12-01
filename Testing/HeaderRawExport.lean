module

import CaseStudies.AlloyRlp.Theorems
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing

/- Exercise the unchanged strict public-statement checker on the complete
transitive Spec vocabulary, including the placement adapter. -/
open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``headerDecodeRaw_correct] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected raw terminal statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

/- Verify the public theorem's exact all-input boundary independently of its
proof: context, one guarded placement-indexed allocator bundle, bytes,
and initial record. -/
open Lean Meta Elab Command in
run_cmd do
  let ci ← getConstInfo ``headerDecodeRaw_correct
  liftTermElabM do
    forallTelescopeReducing ci.type fun xs _ => do
      unless xs.size == 4 do
        throwError "headerDecodeRaw_correct: expected context, hAlloc, bytes and initial only"
      let mut allocCount : Nat := 0
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let ty ← inferType x
        if ← isProp ty then
          unless decl.userName == `hAlloc do
            throwError "headerDecodeRaw_correct: extra proposition premise {decl.userName}"
          forallTelescope ty fun placements body => do
            unless placements.size == 2 && body.isAppOf ``AllocatorContract &&
                body.getAppArgs.size == 2 do
              throwError "headerDecodeRaw_correct: expected one placement binder and exactly one Placeable guard before the allocator bundle"
            unless (← inferType placements[0]!).isConstOf ``Arm64.Obj.MultiPlacement do
              throwError "headerDecodeRaw_correct: allocator binder must be a MultiPlacement"
            let guardTy ← inferType placements[1]!
            unless guardTy == mkApp2 (mkConst ``Arm64.Obj.MultiPlacedLib.Placeable)
                (mkConst ``alloyRlpTierCHeapMultiLib) placements[0]! do
              throwError "headerDecodeRaw_correct: allocator guard must be alloyRlpTierCHeapMultiLib.Placeable of the bound placement"
            unless body.getAppArgs[0]!.isConstOf ``mallocngIface do
              throwError "headerDecodeRaw_correct: allocator interface must be mallocngIface"
            unless body.getAppArgs[1]! == mkApp (mkConst ``rawAllocatorHeapPlacement) placements[0]! do
              throwError "headerDecodeRaw_correct: allocator placement must be rawAllocatorHeapPlacement of the bound placement"
          allocCount := allocCount + 1
      unless allocCount == 1 do
        throwError "headerDecodeRaw_correct: expected exactly one hAlloc premise"

end CaseStudies.AlloyRlp.Testing
