module

import CaseStudies.AlloyRlp.Theorems.ListLength

namespace CaseStudies.AlloyRlp

example : ∀ values : List (BitVec 64),
    alloyRlpMultiLib.subroutineOk "rlp_list_length_u64"
      (fun mpl => callSpec mpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)])
        (u64Slice values) [] (listLengthU64 (values.map BitVec.toNat), []) True 8) :=
  listLengthU64_correct

end CaseStudies.AlloyRlp
