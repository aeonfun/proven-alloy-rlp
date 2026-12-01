module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All eight canonical long-list length widths enter the same first-item
state. The actual two-byte REV and three-to-eight-byte accumulation paths
are covered. The payload and outside suffix remain arbitrary and read-only. -/
theorem heapVecU8_longList_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out : BitVec 64)
    (hwidth : 1 ≤ field.length ∧ field.length ≤ 8)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = heapPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 =
      BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 380#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapU8EntryRegs s0 sf out
        (first :: (field ++ (payload ++ suffix))).length payload.length suffix.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 24 ∗ heapU8SavedRegs (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hwidth
  · exact heapVecU8_longList_one_enter s0 first [d0] payload suffix p out rfl
      hprefix hzero hsize hlarge hb hpc hrun hsp hx0 hx1 hx2
  · heap_long_list_enter [d0, d1], 2
  · heap_long_list_enter [d0, d1, d2], 3
  · heap_long_list_enter [d0, d1, d2, d3], 4
  · heap_long_list_enter [d0, d1, d2, d3, d4], 5
  · heap_long_list_enter [d0, d1, d2, d3, d4, d5], 6
  · heap_long_list_enter [d0, d1, d2, d3, d4, d5, d6], 7
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hwidth
      omega
    subst tail
    heap_long_list_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
