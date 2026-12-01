module

import CaseStudies.AlloyRlp.Theorems.RlpNext

namespace CaseStudies.AlloyRlp

-- Check the unrestricted public contract, not merely a successful decoder domain.
example : ∀ payload initial, alloyRlpTierCMultiLib.subroutineOk "rlp_get_next_u64"
    (fun mpl => rlpNextSpec mpl payload initial) :=
  rlpGetNextU64_correct

-- Reuse the same machine contract at intermediate states and after an error/EOF.
example (initial : List UInt8) :
    alloyRlpTierCMultiLib.subroutineOk "rlp_get_next_u64"
      (fun mpl => rlpNextSpec mpl (rlpNextRemaining [0x80, 1, 0xff]) initial) :=
  rlpGetNextU64_correct _ _

example (initial : List UInt8) :
    alloyRlpTierCMultiLib.subroutineOk "rlp_get_next_u64"
      (fun mpl => rlpNextSpec mpl (rlpNextRemaining [0x81, 1]) initial) :=
  rlpGetNextU64_correct _ _

example (initial : List UInt8) :
    alloyRlpTierCMultiLib.subroutineOk "rlp_get_next_u64"
      (fun mpl => rlpNextSpec mpl (rlpNextRemaining (rlpNextRemaining [1])) initial) :=
  rlpGetNextU64_correct _ _

-- Explicit expected results independently check transactional retry and repeated EOF.
example : rlpNextFields (rlpNextRemaining [0x81, 1]) = (0, 0, 0, 2) := by decide
example : rlpNextRemaining (rlpNextRemaining [0x81, 1]) = [0x81, 1] := by decide
example : rlpNextFields (rlpNextRemaining (rlpNextRemaining [1])) = (0, 0, 0, 0) := by decide
example : rlpNextFields (rlpNextRemaining [0x80, 1, 0xff]) = (1, 1, 1, 0) := by decide

end CaseStudies.AlloyRlp
