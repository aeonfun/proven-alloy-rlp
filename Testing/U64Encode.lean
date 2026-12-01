module

import CaseStudies.AlloyRlp.Theorems.U64Encode

namespace CaseStudies.AlloyRlp

example : ∀ (value : BitVec 64) initial, alloyRlpMultiLib.subroutineOk "rlp_encode_u64"
    (fun mpl => callSpec mpl
      (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
      [] initial (encodeInto (encodeU64 value.toNat) initial)) := u64Encode_correct

end CaseStudies.AlloyRlp
