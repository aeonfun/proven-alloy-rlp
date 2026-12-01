module

public import CaseStudies.AlloyRlp.Spec.AllocatorModel.Common

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- The concrete stock mallocng interface, expressed entirely in Spec vocabulary.
`Proofs.allocatorInterface_upstream` proves equality to the upstream interface. -/
def mallocngIface : VerifiedLibraries.Mallocng.MallocngIface := AllocatorModel.mallocngIface

end CaseStudies.AlloyRlp
