module

import CaseStudies.AlloyRlp.Theorems.BytesEncode

namespace CaseStudies.AlloyRlp

example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_encode_bytes"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
      bytes initial (encodeInto (encodeBytes bytes) initial)) := bytesEncode_correct

end CaseStudies.AlloyRlp
