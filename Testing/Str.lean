module

import CaseStudies.AlloyRlp.Theorems

namespace CaseStudies.AlloyRlp

-- No UTF-8-validity, nonempty-input, or initialized-output restriction.
example : ∀ bytes initial,
    alloyRlpMultiLib.subroutineOk "rlp_header_decode_str"
      (fun mpl => sliceDecodeSpec mpl decodeStr bytes initial) :=
  headerDecodeStr_correct

end CaseStudies.AlloyRlp
