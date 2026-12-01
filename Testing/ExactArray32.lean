module

import CaseStudies.AlloyRlp.Theorems.ExactArray32

namespace CaseStudies.AlloyRlp

-- Arbitrary bytes and initial output, with no fast-path restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_exact_array32"
    (fun mpl => arrayDecodeSpec mpl decodeExactArray32 bytes initial) := decodeExactArray32_correct

end CaseStudies.AlloyRlp
