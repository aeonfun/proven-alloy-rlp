module

import CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import ProofLib.TrustedClosure

namespace CaseStudies.AlloyRlp.Testing

/- Exercise the entire concrete interface closure with the unchanged strict
   public-statement checker, including all copied record and invariant types. -/
theorem allocatorModel_public_surface :
    AllocatorModel.mallocngIface = AllocatorModel.mallocngIface := rfl

open Lean Elab Command ProofLib.TrustedClosure in
run_cmd do
  let (errors, records) ← liftCoreM <|
    auditTrustedClosures #[``allocatorModel_public_surface] true
  unless errors.isEmpty && records.size == 1 do
    throwError "unexpected allocator model public statement audit result"
  for record in records do
    if let some violation := record.violation? then throwError "{violation}"

end CaseStudies.AlloyRlp.Testing
