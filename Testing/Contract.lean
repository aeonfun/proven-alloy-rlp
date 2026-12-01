module

import CaseStudies.AlloyRlp.Theorems
import CaseStudies.AlloyRlp.SpecExamples

namespace CaseStudies.AlloyRlp

-- Check the public theorem at the full, unrestricted list quantifier.
example : ∀ bytes : List UInt8,
    alloyRlpHeaderLib.subroutineOk "rlp_header_decode" (fun _ => headerDecodeSpec bytes) :=
  headerDecode_correct

example : decodeHeader [0xbf, 0, 0, 0, 0, 0, 0, 0] = .error .inputTooShort := by decide
example : decodeHeader [0xbf, 0, 0, 0, 0, 0, 0, 0, 0] = .error .leadingZero := by decide
example : decodeHeader [0xbf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
    .error .inputTooShort := by decide
example : decodeHeader [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] =
    .error .inputTooShort := by decide

end CaseStudies.AlloyRlp
