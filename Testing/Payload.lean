module

import CaseStudies.AlloyRlp.Theorems

namespace CaseStudies.AlloyRlp

-- These checks require the public theorems to discharge the unchanged
-- reviewed contracts, for every input and every initial output buffer.
example : ∀ bytes initial,
    alloyRlpMultiLib.subroutineOk "rlp_header_decode_bytes_string"
      (fun mpl => sliceDecodeSpec mpl decodeBytesString bytes initial) :=
  headerDecodeBytesString_correct

example : ∀ bytes initial,
    alloyRlpMultiLib.subroutineOk "rlp_header_decode_bytes_list"
      (fun mpl => sliceDecodeSpec mpl decodeBytesList bytes initial) :=
  headerDecodeBytesList_correct

end CaseStudies.AlloyRlp
