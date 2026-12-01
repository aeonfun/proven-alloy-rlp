module

import CaseStudies.AlloyRlp.Theorems.HeapBytes
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing

/- Invoke the unchanged official public-statement checker, including the
transitive definition walk through the concrete allocator's Spec vocabulary. -/
open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``CaseStudies.AlloyRlp.decodeBytes_correct] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected Bytes decoder statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

end CaseStudies.AlloyRlp.Testing
