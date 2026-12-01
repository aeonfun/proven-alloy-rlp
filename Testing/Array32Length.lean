module

import CaseStudies.AlloyRlp.Theorems.Array32Length

namespace CaseStudies.AlloyRlp

example : ∀ bytes, alloyRlpMultiLib.subroutineOk "rlp_length_array32"
    (fun mpl => callSpec mpl (fun m => [(.x0, m.input)])
      bytes [] (array32Length bytes, []) (bytes.length = 32)) := array32Length_correct

end CaseStudies.AlloyRlp
