module

import CaseStudies.AlloyRlp.Theorems.Array32Encode

namespace CaseStudies.AlloyRlp

example : ∀ bytes initial, alloyRlpMultiLib.subroutineOk "rlp_encode_array32"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, m.input), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
      bytes initial (encodeInto (encodeArray32 bytes) initial) (bytes.length = 32)) :=
  array32Encode_correct

end CaseStudies.AlloyRlp
