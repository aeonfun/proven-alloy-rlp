module

import CaseStudies.AlloyRlp.Theorems.U32

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u32"
    (fun mpl => scalarDecodeSpec mpl decodeU32 bytes initial) := decodeU32_correct

end CaseStudies.AlloyRlp
