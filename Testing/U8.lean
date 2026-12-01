module

import CaseStudies.AlloyRlp.Theorems.U8

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u8"
    (fun mpl => scalarDecodeSpec mpl decodeU8 bytes initial) := decodeU8_correct

end CaseStudies.AlloyRlp
