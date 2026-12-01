module

import CaseStudies.AlloyRlp.Theorems.NonZeroLength

namespace CaseStudies.AlloyRlp

example : ∀ value : BitVec 64,
    alloyRlpTierCMultiLib.subroutineOk "rlp_length_nonzero_u64"
      (fun mpl => tierCCallSpec mpl (fun _ => [(.x0, value)])
        [] [] (fun _ => (nonZeroU64Length value.toNat, []))) := nonZeroLength_correct

end CaseStudies.AlloyRlp
