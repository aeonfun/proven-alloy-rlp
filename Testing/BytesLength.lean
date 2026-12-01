module

import CaseStudies.AlloyRlp.Theorems.BytesLength

namespace CaseStudies.AlloyRlp

example : ∀ bytes, alloyRlpMultiLib.subroutineOk "rlp_length_bytes"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
      bytes [] (bytesLength bytes, [])) := bytesLength_correct

end CaseStudies.AlloyRlp
