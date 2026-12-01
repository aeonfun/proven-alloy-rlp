module

import CaseStudies.AlloyRlp.Theorems.ListEncode

namespace CaseStudies.AlloyRlp

example : ∀ (values : List (BitVec 64)) initial,
    alloyRlpMultiLib.subroutineOk "rlp_encode_list_u64"
      (fun mpl => callSpec mpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        (u64Slice values) initial
        (encodeInto (encodeListU64 (values.map BitVec.toNat)) initial) True 8) :=
  encodeListU64_correct

end CaseStudies.AlloyRlp
