module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderShape
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64LongEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- The real canonical nonempty-list entry state, derived from the existing
decoder input alone. Covers short headers and all eight long length widths;
neither scalar success nor a caller-supplied wire decomposition is assumed. -/
theorem heapVecU64_list_enter [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 420#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 144#64) 144)
      (sepPost (fun sf => heapU64EntryRegs s0 sf out bytes.length
        header.payloadLength (bytes.length - off - header.payloadLength))
        (inputBytes p bytes ∗
          heapU64LoopLocals (s0.sp - 144#64) (p + BitVec.ofNat 64 off)
            8#64 0 0 header.payloadLength ∗
          memRegion (s0.sp - 104#64) 24 ∗ heapU64SavedRegs (s0.sp - 144#64) s0)) := by
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  generalize hsize : header.payloadLength = n at *
  cases hshape with
  | short first payload suffix hp hne hs =>
    have hrem : (first :: (payload ++ suffix)).length - 1 - payload.length =
        suffix.length := by simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact heapVecU64_shortList_enter s0 first payload suffix p out hp hne hs hb
      hpc hrun hsp hx0 hx1 hx2
  | long first field payload suffix hw hp hz hs hlarge =>
    have hrem : (first :: (field ++ (payload ++ suffix))).length -
        (1 + field.length) - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact heapVecU64_longList_enter s0 first field payload suffix p out hw hp hz hs hlarge hb
      hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp.Proofs
