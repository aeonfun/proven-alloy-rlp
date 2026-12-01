module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntryProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option Elab.async false
attribute [local wp_norm] pair_length fold_byte fold_byte_nat BitVec.or_zero

theorem appendCore_longList_8_enter [RlpTierCHeapPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (payload suffix : List UInt8) (p cursor out vec : BitVec 64)
    (hprefix : first.toNat = 247 + 8)
    (hzero : [d0, d1, d2, d3, d4, d5, d6, d7].head? ≠ some 0)
    (hsize : payload.length = bigEndian [d0, d1, d2, d3, d4, d5, d6, d7]) (hlarge : 56 ≤ payload.length)
    (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = tchPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 340#64) s0
      (inputBytes p (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))).length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x0 = out ∧ sf.readReg64 .x1 = cursor ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 payload.length ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ (payload ++ suffix))) ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + 8 + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          memRegion (s0.sp - 112#64) 8 ∗
          ((s0.sp - 104#64) ↦₆₄ (p + BitVec.ofNat 64 (1 + 8))) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗
          memRegion (s0.sp - 88#64) 24 ∗ appendCoreSaved (s0.sp - 112#64) s0)) := by
  append_long_list_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
