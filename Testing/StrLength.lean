module

import CaseStudies.AlloyRlp.Theorems.StrLength

namespace CaseStudies.AlloyRlp

example : ∀ bytes, alloyRlpTierCMultiLib.subroutineOk "rlp_length_str"
    (fun mpl => tierCCallSpec mpl
      (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
      bytes [] (fun _ => (strLength bytes, []))) := strLength_correct

end CaseStudies.AlloyRlp
