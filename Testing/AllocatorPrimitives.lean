module

import CaseStudies.AlloyRlp.Proofs.AllocatorPrimitives
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing
open Arm64 AllocatorPrimitives

/- Exercise all nine spellings in a statement that the actual public checker
   must accept. The upstream equivalences are checked separately in Proofs. -/
theorem allocatorPrimitives_surface (γ : GhostName) (L : BitVec 64 → Option Nat)
    (p : BitVec 64) (v : Nat) (len : Nat) :
    (ghostMapAuth γ L).holds (ghostMapAuthHeap γ L) ∧
    (ghostMapElem γ p v).holds (ghostMapElemHeap γ p v) ∧
    (AllocatorPrimitives.memMapped p len).holds (AllocatorPrimitives.mappedHeap p len) ∧
    (unpack64 p).length = 8 ∧ (unpack32 (p.extractLsb' 0 32)).length = 4 ∧
    (unpack16 (p.extractLsb' 0 16)).length = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``allocatorPrimitives_surface] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected allocator primitive statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

end CaseStudies.AlloyRlp.Testing
