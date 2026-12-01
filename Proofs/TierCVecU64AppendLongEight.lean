module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual canonical long-list entry, before any scalar is inspected. -/
theorem pure_tierCVecU64_append_long_eight_enter [RlpTierCHeapPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (payload suffix : List UInt8) (cursor p vec : BitVec 64)
    (hprefix : first.toNat = 255) (hz : d0 ≠ 0)
    (hsize : payload.length = bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) (hlarge : 56 ≤ payload.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor)
    (hx2 : s0.readReg64 .x2 = vec) :
    TierCU64AppendLongEntry s0 first [d0, d1, d2, d3, d4, d5, d6, d7] payload suffix cursor p vec := by
  tierc_u64_append_long_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
