module

import CaseStudies.AlloyRlp.Mutants.More

namespace CaseStudies.AlloyRlp.Testing.MoreMutants
open Arm64

-- The return count is part of the reviewed encoder ABI even when all bytes agree.
example :
    Mutants.EncodeMiscount.actualRecord = Mutants.EncodeMiscount.expectedRecord ∧
    (2 : BitVec 64) ≠ BitVec.ofNat 64 Mutants.EncodeMiscount.expectedCode := by
  decide

-- Header-only and whole-payload decoding intentionally have different cursor counts.
example : outputFields [0x81, 0x80] = (0, 1, 1, 0) ∧
    sliceFields (decodeBytesString [0x81, 0x80]) = (1, 1, 2, 0) := by decide

-- A full vector must retain its old element and the new element, regardless of
-- the allocator's choice of address and capacity.
example : (decodeAppendU64 [7] [0xc1, 1]).values = [7, 1] := by decide
example :
    Mutants.VecGrowthLoss.finalState.mem.read64 0x40008 ≠
      BitVec.ofNat 64 (decodeAppendU64 [7] Mutants.VecGrowthLoss.input).values.length :=
  Mutants.VecGrowthLoss.length_violates_spec

-- Classification is observable independently of malformed-versus-valid status.
example : outputFields [0xb9, 0, 56] = (0, 0, 0, 3) := by decide
example : scalarFields (decodeU64 [0x89, 1, 0, 0, 0, 0, 0, 0, 0, 0]) =
    (0, 0, 0, 6) := by decide

end CaseStudies.AlloyRlp.Testing.MoreMutants
