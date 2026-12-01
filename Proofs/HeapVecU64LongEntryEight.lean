module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapVecU64_longList_eight_enter [RlpHeapPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (payload suffix : List UInt8) (p out : BitVec 64)
    (hprefix : first.toNat = 247 + ([d0, d1, d2, d3, d4, d5, d6, d7]).length)
    (hzero : ([d0, d1, d2, d3, d4, d5, d6, d7]).head? ≠ some 0)
    (hsize : payload.length = bigEndian ([d0, d1, d2, d3, d4, d5, d6, d7])) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (([d0, d1, d2, d3, d4, d5, d6, d7]) ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = heapPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 =
      BitVec.ofNat 64 (first :: (([d0, d1, d2, d3, d4, d5, d6, d7]) ++ (payload ++ suffix))).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 420#64) s0
      (inputBytes p (first :: (([d0, d1, d2, d3, d4, d5, d6, d7]) ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 144#64) 144)
      (sepPost (fun sf => heapU64EntryRegs s0 sf out
        (first :: (([d0, d1, d2, d3, d4, d5, d6, d7]) ++ (payload ++ suffix))).length payload.length suffix.length)
        (inputBytes p (first :: (([d0, d1, d2, d3, d4, d5, d6, d7]) ++ (payload ++ suffix))) ∗
          heapU64LoopLocals (s0.sp - 144#64) (p + BitVec.ofNat 64 (1 + ([d0, d1, d2, d3, d4, d5, d6, d7]).length))
            8#64 0 0 payload.length ∗
          memRegion (s0.sp - 104#64) 24 ∗ heapU64SavedRegs (s0.sp - 144#64) s0)) := by
  heap64_long_list_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
