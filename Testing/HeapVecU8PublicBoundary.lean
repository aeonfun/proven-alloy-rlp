module

import all CaseStudies.AlloyRlp.Testing.AllocatorContract
import CaseStudies.AlloyRlp.Theorems.HeapVecU8
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing

/- Run the actual public-statement checker, including its transitive
definition walk. The reviewed allocator bundle now has specification-only
vocabulary, with no change to any declaration body or contract clause. -/
open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``allocatorContract_exactly_restricted_upstream] true
  unless errors.isEmpty do
    throwError "unexpected allocator-bundle statement audit result"
  let [record] := records.toList
    | throwError "expected exactly one allocator-bundle statement audit record"
  if let some violation := record.violation? then
    throwError "allocator bundle is not public specification vocabulary: {violation}"

/- The public theorem now uses the equal package-local Spec interface. Its
entire statement closure must pass the actual strict checker. -/
open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``CaseStudies.AlloyRlp.decodeVecU8_correct] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected concrete decoder statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

end CaseStudies.AlloyRlp.Testing
