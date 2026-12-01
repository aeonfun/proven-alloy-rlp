module

import CaseStudies.AlloyRlp.Theorems.FixedEncode

namespace CaseStudies.AlloyRlp

example : ∀ (value : BitVec 64) initial,
    alloyRlpTierCMultiLib.subroutineOk "rlp_encode_fixed_size_u64"
      (fun mpl => tierCCallSpec mpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (fun _ => encodeFixedSizeU64Into value.toNat initial)) := fixedEncode_correct

end CaseStudies.AlloyRlp
