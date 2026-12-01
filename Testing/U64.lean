module

import CaseStudies.AlloyRlp.Theorems.U64

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u64"
    (fun mpl => scalarDecodeSpec mpl decodeU64 bytes initial) := decodeU64_correct

end CaseStudies.AlloyRlp
