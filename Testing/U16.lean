module

import CaseStudies.AlloyRlp.Theorems.U16

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u16"
    (fun mpl => scalarDecodeSpec mpl decodeU16 bytes initial) := decodeU16_correct

end CaseStudies.AlloyRlp
