module

import CaseStudies.AlloyRlp.Theorems.RlpNew

namespace CaseStudies.AlloyRlp

example : ∀ bytes initial, alloyRlpTierCMultiLib.subroutineOk "rlp_new"
    (fun mpl => tierCCallSpec mpl (decoderArgs bytes) bytes initial
      (fun m => rlpNewResult m.input.toNat bytes initial) (initial.length = 16) 1 8) :=
  rlpNew_correct

end CaseStudies.AlloyRlp
