module

import CaseStudies.AlloyRlp.Theorems.U64Length

namespace CaseStudies.AlloyRlp

example : ∀ value : BitVec 64, alloyRlpMultiLib.subroutineOk "rlp_length_u64"
    (fun mpl => lengthSpec mpl [(.x0, value)] (u64Length value.toNat)) := u64Length_correct

end CaseStudies.AlloyRlp
