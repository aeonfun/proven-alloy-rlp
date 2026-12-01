module

import CaseStudies.AlloyRlp.Theorems.U128Encode

namespace CaseStudies.AlloyRlp

example : ∀ (lo hi : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_u128"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, lo), (.x1, hi), (.x2, m.output),
        (.x3, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeU128 (u128Value lo hi)) initial)) := u128Encode_correct

end CaseStudies.AlloyRlp
