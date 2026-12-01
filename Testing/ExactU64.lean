module

import CaseStudies.AlloyRlp.Theorems.ExactU64

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_exact_u64"
    (fun mpl => scalarDecodeSpec mpl decodeExactU64 bytes initial) := decodeExactU64_correct

end CaseStudies.AlloyRlp
