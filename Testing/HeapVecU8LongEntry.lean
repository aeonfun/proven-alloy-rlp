module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderEntry

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs

set_option maxRecDepth 16384

example : decodeHeader ([249, 1, 0] ++ List.replicate 256 128 ++ [0, 255]) =
    .ok (⟨true, 256⟩, 3) := by decide
example : decodeBytesList ([249, 1, 0] ++ List.replicate 256 128 ++ [0, 255]) =
    .ok (List.replicate 256 128, 259) := by decide
example : decodeHeader [249, 0, 56] = .error .leadingZero := by decide
example : decodeHeader [250, 1, 0, 0] = .error .inputTooShort := by decide
example : decodeHeader [255, 1, 0, 0, 0, 0, 0, 0, 0] = .error .inputTooShort := by decide

/-- The shape premise is derived from the reviewed model, never assumed of
arbitrary machine inputs. Payload validity is deliberately not needed. -/
example (bytes : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength) :
    HeapU8ListHeaderShape bytes header.payloadLength off :=
  heapU8ListHeaderShape_of_decode bytes header off ho hl hn

example : HeapU8ListHeaderShape [193, 0, 255] 1 1 :=
  heapU8ListHeaderShape_of_decode [193, 0, 255] ⟨true, 1⟩ 1 (by decide) rfl (by decide)

example : HeapU8ListHeaderShape
    ([249, 1, 0] ++ List.replicate 256 128 ++ [0, 255]) 256 3 :=
  heapU8ListHeaderShape_of_decode
    ([249, 1, 0] ++ List.replicate 256 128 ++ [0, 255]) ⟨true, 256⟩ 3
    (by decide) rfl (by decide)

/-- Covers every width from one through eight, arbitrary relocation, state,
opaque payload and suffix, and exact raw parts and saved frame. -/
example [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out : BitVec 64)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 247 + field.length) (hz : field.head? ≠ some 0)
    (hs : payload.length = bigEndian field) (hl : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = heapPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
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
          memRegion (s0.sp - 88#64) 24 ∗ heapU8SavedRegs (s0.sp - 128#64) s0)) :=
  heapVecU8_longList_enter s0 first field payload suffix p out
    hw hp hz hs hl hb hpc hrun hsp hx0 hx1 hx2

/-- No extra shape premise at the general header-to-loop entry point. -/
example [RlpHeapPlaced] (s0 : State) (bytes : List UInt8)
    (header : Header) (off : Nat) (p out : BitVec 64)
    (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 380#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapU8EntryRegs s0 sf out bytes.length
        header.payloadLength (bytes.length - off - header.payloadLength))
        (inputBytes p bytes ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 off)
            1#64 0 0 header.payloadLength ∗
          memRegion (s0.sp - 88#64) 24 ∗ heapU8SavedRegs (s0.sp - 128#64) s0)) :=
  heapVecU8_list_enter s0 bytes header off p out ho hl hn hb hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp
