module

import CaseStudies.AlloyRlp.Theorems.HeaderLength

namespace CaseStudies.AlloyRlp

example : ∀ (flag size : BitVec 64), alloyRlpMultiLib.subroutineOk "rlp_header_length"
    (fun mpl => lengthSpec mpl [(.x0, flag), (.x1, size)]
      (headerLength ⟨flag != 0, size.toNat⟩)) := headerLength_correct

end CaseStudies.AlloyRlp
