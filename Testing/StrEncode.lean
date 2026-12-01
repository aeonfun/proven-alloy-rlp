module

import CaseStudies.AlloyRlp.Theorems.StrEncode

namespace CaseStudies.AlloyRlp

example : ∀ bytes initial, alloyRlpTierCMultiLib.subroutineOk "rlp_encode_str"
    (fun mpl => tierCCallSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length),
        (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
      bytes initial (fun _ => encodeStrInto bytes initial)) := strEncode_correct

end CaseStudies.AlloyRlp
