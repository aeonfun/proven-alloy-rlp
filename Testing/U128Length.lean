module

import CaseStudies.AlloyRlp.Theorems.U128Length

namespace CaseStudies.AlloyRlp

example : ∀ lo hi : BitVec 64, alloyRlpMultiLib.subroutineOk "rlp_length_u128"
    (fun mpl => lengthSpec mpl [(.x0, lo), (.x1, hi)]
      (u128Length (u128Value lo hi))) := u128Length_correct

end CaseStudies.AlloyRlp
