module

import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
import ProofLib.SepLogic

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib

/-- R4's two descriptors may borrow the same nonempty child. Read-only
ownership is duplicable, including through the separating conjunction. -/
theorem tierCNestedInput_repeated_child (input p : BitVec 64) (bytes : List UInt8) :
    tierCNestedInput input [bytes, bytes] [p, p] =
      inputBytes input (tierCNestedInputRecord [bytes, bytes] [p, p]) ∗ inputBytes p bytes := by
  simp [tierCNestedInput, sepAll, inputBytes, pointsToBytesRO_dup]

/-- The concrete repeated-child example reduces to one owned input byte. -/
example (input p : BitVec 64) :
    tierCNestedInput input [[0x01], [0x01]] [p, p] =
      inputBytes input (wordLE p.toNat ++ wordLE 1 ++ wordLE p.toNat ++ wordLE 1) ∗
        inputBytes p [0x01] := by
  rw [tierCNestedInput_repeated_child]
  simp [tierCNestedInputRecord, List.append_assoc]

/-- R4's repeated one-byte vectors have a four-byte outer list payload. -/
example : encodeVecVecU8 [[0x01], [0x01]] = [0xc4, 0xc1, 0x01, 0xc1, 0x01] := by decide

end CaseStudies.AlloyRlp.Testing
