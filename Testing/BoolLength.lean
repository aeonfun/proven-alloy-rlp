module

import CaseStudies.AlloyRlp.Theorems.BoolLength

namespace CaseStudies.AlloyRlp

example : ∀ flag : BitVec 64, alloyRlpMultiLib.subroutineOk "rlp_length_bool"
    (fun mpl => lengthSpec mpl [(.x0, flag)] (boolLength (flag != 0))) := boolLength_correct

end CaseStudies.AlloyRlp
