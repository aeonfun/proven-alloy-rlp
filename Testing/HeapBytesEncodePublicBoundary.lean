module

import CaseStudies.AlloyRlp.Theorems.HeapBytesEncode
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing

/- The public theorem now uses the equal package-local Spec interface. Its
entire statement closure must pass the actual strict checker. -/
open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``CaseStudies.AlloyRlp.encodeBytesVec_correct] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected concrete encoder statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

end CaseStudies.AlloyRlp.Testing
