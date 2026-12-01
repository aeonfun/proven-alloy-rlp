module

import CaseStudies.AlloyRlp.Theorems.HeapUnconditional

namespace CaseStudies.AlloyRlp.Testing

/- The public types must be the named specifications themselves. This checks
all sixteen bindings without accepting a theorem that merely resembles them. -/
open Lean Elab Command in
run_cmd do
  for (thm, target) in [
      (``headerDecodeRaw_correct, ``HeaderDecodeRawCorrect),
      (``headerDecodeRaw_correct_unconditional, ``HeaderDecodeRawCorrectUnconditional),
      (``tierCDecodeVecU64_correct, ``TierCDecodeVecU64Correct),
      (``tierCDecodeVecU64_correct_unconditional, ``TierCDecodeVecU64CorrectUnconditional),
      (``decodeVecVecU8_correct, ``DecodeVecVecU8Correct),
      (``decodeVecVecU8_correct_unconditional, ``DecodeVecVecU8CorrectUnconditional),
      (``encodeVecU64_correct, ``EncodeVecU64Correct),
      (``encodeVecU64_correct_unconditional, ``EncodeVecU64CorrectUnconditional),
      (``lengthVecU64_correct, ``LengthVecU64Correct),
      (``lengthVecU64_correct_unconditional, ``LengthVecU64CorrectUnconditional),
      (``encodeVecVecU8_correct, ``EncodeVecVecU8Correct),
      (``encodeVecVecU8_correct_unconditional, ``EncodeVecVecU8CorrectUnconditional),
      (``lengthVecVecU8_correct, ``LengthVecVecU8Correct),
      (``lengthVecVecU8_correct_unconditional, ``LengthVecVecU8CorrectUnconditional),
      (``decodeAppendU64_correct, ``DecodeAppendU64Correct),
      (``decodeAppendU64_correct_unconditional, ``DecodeAppendU64CorrectUnconditional)] do
    let ci ← getConstInfo thm
    unless ci.type.isConstOf target do
      throwError "{thm}: expected the named specification {target}"

end CaseStudies.AlloyRlp.Testing
