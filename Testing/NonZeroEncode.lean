module

import CaseStudies.AlloyRlp.Theorems.NonZeroEncode

namespace CaseStudies.AlloyRlp

example : ∀ (value : BitVec 64) initial,
    alloyRlpTierCMultiLib.subroutineOk "rlp_encode_nonzero_u64"
      (fun mpl => tierCCallSpec mpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (fun _ => encodeNonZeroU64Into value.toNat initial)) := nonZeroEncode_correct

end CaseStudies.AlloyRlp
