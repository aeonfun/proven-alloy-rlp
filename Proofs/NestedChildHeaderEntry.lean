module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderShape
public import CaseStudies.AlloyRlp.Proofs.NestedChildLongEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- The real canonical nonempty-list entry state, derived from the existing
decoder input alone. Covers short headers and all eight long length widths;
neither scalar success nor a caller-supplied wire decomposition is assumed. -/
theorem nestedChild_list_enter [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (p out slice : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice header.payloadLength)
        (inputBytes p bytes ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 off)
            1#64 0 0 header.payloadLength ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  generalize hsize : header.payloadLength = n at *
  cases hshape with
  | short first payload suffix hp hne hs =>
    have hrem : (first :: (payload ++ suffix)).length - 1 - payload.length =
        suffix.length := by simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact nestedChild_shortList_enter s0 first payload suffix p out slice hp hne hs hb
      hpc hrun hsp hx0 hx1
  | long first field payload suffix hw hp hz hs hlarge =>
    have hrem : (first :: (field ++ (payload ++ suffix))).length -
        (1 + field.length) - payload.length = suffix.length := by
      simp only [List.length_cons, List.length_append]; omega
    rw [hrem]
    exact nestedChild_longList_enter s0 first field payload suffix p out slice hw hp hz hs hlarge hb
      hpc hrun hsp hx0 hx1

end CaseStudies.AlloyRlp.Proofs
