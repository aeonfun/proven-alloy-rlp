module

import CaseStudies.AlloyRlp.Theorems.Array32

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_array32"
    (fun mpl => arrayDecodeSpec mpl decodeArray32 bytes initial) := decodeArray32_correct

end CaseStudies.AlloyRlp
