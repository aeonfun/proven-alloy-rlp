module

import CaseStudies.AlloyRlp.Theorems.BoolEncode

namespace CaseStudies.AlloyRlp

example : ∀ (flag : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_bool"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, flag), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeBool (flag != 0)) initial)) := boolEncode_correct

end CaseStudies.AlloyRlp
