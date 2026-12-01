module

import CaseStudies.AlloyRlp.Theorems.Bool

namespace CaseStudies.AlloyRlp

-- The public contract has no fast-path, nonempty-input, or output-value restriction.
example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_decode_bool"
    (fun mpl => boolDecodeSpec mpl bytes initial) := decodeBool_correct

end CaseStudies.AlloyRlp
