module

import CaseStudies.AlloyRlp.Theorems.U128

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_u128"
    (fun mpl => scalarDecodeSpec mpl decodeU128 bytes initial) := decodeU128_correct

end CaseStudies.AlloyRlp
