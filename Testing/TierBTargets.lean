module

import CaseStudies.AlloyRlp.Theorems.HeapUnconditional

namespace CaseStudies.AlloyRlp.Testing

/- The public types must be the named specifications themselves. This checks
all twelve bindings without accepting a theorem that merely resembles them. -/
open Lean Elab Command in
run_cmd do
  for (thm, target) in [
      (``decodeVecU8_correct, ``DecodeVecU8Correct),
      (``decodeBytes_correct, ``DecodeBytesCorrect),
      (``decodeString_correct, ``DecodeStringCorrect),
      (``decodeVecU64_correct, ``DecodeVecU64Correct),
      (``encodeU64Vec_correct, ``EncodeU64VecCorrect),
      (``encodeBytesVec_correct, ``EncodeBytesVecCorrect),
      (``decodeVecU8_correct_unconditional, ``DecodeVecU8CorrectUnconditional),
      (``decodeBytes_correct_unconditional, ``DecodeBytesCorrectUnconditional),
      (``decodeString_correct_unconditional, ``DecodeStringCorrectUnconditional),
      (``decodeVecU64_correct_unconditional, ``DecodeVecU64CorrectUnconditional),
      (``encodeU64Vec_correct_unconditional, ``EncodeU64VecCorrectUnconditional),
      (``encodeBytesVec_correct_unconditional, ``EncodeBytesVecCorrectUnconditional)] do
    let ci ← getConstInfo thm
    unless ci.type.isConstOf target do
      throwError "{thm}: expected the named specification {target}"

end CaseStudies.AlloyRlp.Testing
