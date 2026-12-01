module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendLongEntry
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderShape

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Every successful nonempty outer-list header reaches the actual payload
loop with the exact cursor and saved stack frame. The wire decomposition is
derived from the reviewed parser, including all eight long widths. -/
theorem appendCore_list_enter [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (p cursor out vec : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = tchPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 340#64) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x0 = out ∧ sf.readReg64 .x1 = cursor ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 header.payloadLength ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p bytes ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
          memRegion (s0.sp - 112#64) 8 ∗
          ((s0.sp - 104#64) ↦₆₄ (p + BitVec.ofNat 64 off)) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 header.payloadLength) ∗
          memRegion (s0.sp - 88#64) 24 ∗ appendCoreSaved (s0.sp - 112#64) s0)) := by
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  generalize hsize : header.payloadLength = n at *
  cases hshape with
  | short first payload suffix hp hne hs =>
    have hrem : (first :: (payload ++ suffix)).length - 1 - payload.length =
        suffix.length := by simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact appendCore_shortList_enter s0 first payload suffix p cursor out vec hp hne hs hb
      hpc hrun hsp hx0 hx1 hx2
  | long first field payload suffix hw hp hz hs hlarge =>
    have hrem : (first :: (field ++ (payload ++ suffix))).length -
        (1 + field.length) - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact appendCore_longList_enter s0 first field payload suffix p cursor out vec hw hp hz hs hlarge hb
      hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp.Proofs
