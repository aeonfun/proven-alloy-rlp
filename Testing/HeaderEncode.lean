module

import CaseStudies.AlloyRlp.Theorems.HeaderEncode

namespace CaseStudies.AlloyRlp

-- All 64-bit lengths and flags, every initial output, no width or capacity restriction.
example : ∀ (flag size : BitVec 64) initial,
    alloyRlpMultiLib.subroutineOk "rlp_header_encode"
      (fun mpl => callSpec mpl
        (fun m => [(.x0, flag), (.x1, size), (.x2, m.output),
          (.x3, BitVec.ofNat 64 initial.length)])
        [] initial (encodeInto (encodeHeader ⟨flag != 0, size.toNat⟩) initial)) :=
  headerEncode_correct

end CaseStudies.AlloyRlp
