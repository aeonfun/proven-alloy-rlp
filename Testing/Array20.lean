module

import CaseStudies.AlloyRlp.Theorems.Array20

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_array20"
    (fun mpl => arrayDecodeSpec mpl decodeArray20 bytes initial) := decodeArray20_correct

end CaseStudies.AlloyRlp
