module

import CaseStudies.AlloyRlp.Theorems
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj

/- Importing only the public theorem collection exposes the exact reviewed
contract at the real interface for arbitrary bytes and initial records. -/
example (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_append_u64"
      (fun mpl => tierCAppendSpec mpl {ctx with iface := mallocngIface}
        bytes old data capacity oldConsumed oldError) :=
  decodeAppendU64_correct ctx hAlloc bytes old data capacity oldConsumed oldError

/- Reject any extra proposition premise, input restriction or interface law,
including one hidden inside the placement-indexed allocator premise. -/
open Lean Meta Elab Command in
run_cmd do
  let ci ← getConstInfo ``decodeAppendU64_correct
  liftTermElabM do
    forallTelescopeReducing ci.type fun xs _ => do
      unless xs.size == 8 do
        throwError "decodeAppendU64_correct: expected context, hAlloc and the six unrestricted input arguments only"
      let mut allocCount : Nat := 0
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let ty ← inferType x
        if ← isProp ty then
          unless decl.userName == `hAlloc do
            throwError "decodeAppendU64_correct: extra proposition premise {decl.userName}"
          forallTelescope ty fun placements body => do
            unless placements.size == 2 && body.isAppOf ``AllocatorContract &&
                body.getAppArgs.size == 2 do
              throwError "decodeAppendU64_correct: expected one placement binder and exactly one Placeable guard before the allocator bundle"
            unless (← inferType placements[0]!).isConstOf ``Arm64.Obj.MultiPlacement do
              throwError "decodeAppendU64_correct: allocator binder must be a MultiPlacement"
            let guardTy ← inferType placements[1]!
            unless guardTy == mkApp2 (mkConst ``Arm64.Obj.MultiPlacedLib.Placeable)
                (mkConst ``alloyRlpTierCHeapMultiLib) placements[0]! do
              throwError "decodeAppendU64_correct: allocator guard must be alloyRlpTierCHeapMultiLib.Placeable of the bound placement"
            unless body.getAppArgs[0]!.isConstOf ``mallocngIface do
              throwError "decodeAppendU64_correct: allocator interface must be mallocngIface"
            unless body.getAppArgs[1]! == mkApp (mkConst ``rawAllocatorHeapPlacement) placements[0]! do
              throwError "decodeAppendU64_correct: allocator placement must be rawAllocatorHeapPlacement of the bound placement"
          allocCount := allocCount + 1
      unless allocCount == 1 do
        throwError "decodeAppendU64_correct: expected exactly one hAlloc premise"

open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``CaseStudies.AlloyRlp.decodeAppendU64_correct] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected append statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

end CaseStudies.AlloyRlp.Testing
