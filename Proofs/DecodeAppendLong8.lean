module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongFieldProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option Elab.async false
attribute [local wp_norm] BitVec.or_zero pair_length fold_byte fold_byte_nat

/-- Execute the actual 8-digit long length field and its complete header-error
return. The two-byte REV path and longer byte loops use their real code. -/
theorem appendCore_long_8_error [RlpTierCHeapPlaced]
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 191 ∨ first.toNat = 255) (hz : d0 ≠ 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) :
    let prog := tchPC0.rebase tchPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_append::<u64>")
      (appendCoreHeaderSpec (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail))
        (if bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length then 6 else 2)) := by
  append_long_field_error [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
