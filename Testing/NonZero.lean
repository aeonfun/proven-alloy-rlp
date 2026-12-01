module

import CaseStudies.AlloyRlp.Theorems.NonZero

namespace CaseStudies.AlloyRlp

-- The exact reviewed contract, for arbitrary input and initial output bytes.
example : ∀ bytes initial, alloyRlpTierCMultiLib.subroutineOk "rlp_decode_nonzero_u64"
    (fun mpl => tierCCallSpec mpl (decoderArgs bytes) bytes initial
      (fun _ => ((nonZeroFields bytes).2.2.2, fourWords (nonZeroFields bytes)))
      (initial.length = 32) 1 8) := decodeNonZeroU64_correct

-- Canonical zero, noncanonical zero, trailing bytes, and the full u64 range.
example : nonZeroFields [0x80, 0xff] = (0, 0, 0, 13) := by decide
example : nonZeroFields [0] = (0, 0, 0, 3) := by decide
example : nonZeroFields [0x81, 0] = (0, 0, 0, 2) := by decide
example : nonZeroFields [1, 0x81, 0] = (1, 0, 1, 0) := by decide
example : nonZeroFields [0x88, 255, 255, 255, 255, 255, 255, 255, 255, 0] =
    (2^64 - 1, 0, 9, 0) := by decide

end CaseStudies.AlloyRlp
