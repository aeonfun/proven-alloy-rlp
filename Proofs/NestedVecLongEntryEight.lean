module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLongEntryBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual canonical 8-byte outer length field, with arbitrary payload and suffix. -/
theorem pure_nestedVec_longList_eight_enter [RlpTierCHeapPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (payload suffix : List UInt8) (p out : BitVec 64)
    (hprefix : first.toNat = 255) (hz : d0 ≠ 0)
    (hsize : payload.length = bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) (hlarge : 56 ≤ payload.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))).length)
    (hx2 : s0.readReg64 .x2 = out) :
    nestedVecLongEntryGoal s0 first [d0, d1, d2, d3, d4, d5, d6, d7] payload suffix p out := by
  nested_vec_long_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
