module

import CaseStudies.AlloyRlp.Theorems.IterEncode

namespace CaseStudies.AlloyRlp

example : ∀ (values : List (BitVec 64)) initial,
    alloyRlpTierCMultiLib.subroutineOk "rlp_encode_iter_u64"
      (fun mpl => tierCCallSpec mpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length),
          (.x2, m.output), (.x3, BitVec.ofNat 64 initial.length)])
        (u64Slice values) initial
        (fun _ => encodeIterU64Into (values.map BitVec.toNat) initial) True 8) := iterEncode_correct

end CaseStudies.AlloyRlp
