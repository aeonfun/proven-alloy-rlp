module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Entry

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs

example : decodeBytesList [193, 0, 255] = .ok ([0], 2) := by decide
example : decodeVecU8Result [193, 0, 255] = { error := 3 } := by decide
example : decodeVecU8Result [193, 129, 128] = { error := 1 } := by decide
example : decodeVecU8Result [194, 129, 0, 128] = { error := 2 } := by decide
example : decodeVecU8Result [195, 130, 128, 0, 255] = { error := 6 } := by decide
example : decodeVecU8Result [193, 192, 0] = { error := 9 } := by decide
example : decodeVecU8Result [194, 184, 0, 56] = { error := 3 } := by decide
example : decodeVecU8Result [194, 184, 1, 128] = { error := 4 } := by decide
example : decodeVecU8Result ([248, 56, 0] ++ List.replicate 55 1 ++ [255]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([248, 56, 130, 128, 0] ++ List.replicate 53 1 ++ [0]) =
    { error := 6 } := by decide
example : decodeVecU8Result [199, 128, 1, 127, 129, 128, 129, 255, 0, 255] =
    ⟨[0, 1, 127, 128, 255], 5, 8, 0⟩ := by decide
example : decodeVecU8Result ([248, 56] ++ List.replicate 56 128 ++ [0]) =
    ⟨List.replicate 56 0, 56, 58, 0⟩ := by decide

/-- The outer header is independent of whether its opaque items are valid. -/
example (first : UInt8) (payload suffix : List UInt8)
    (hp : first.toNat = 192 + payload.length) (hs : payload.length ≤ 55) :
    decodeBytesList (first :: (payload ++ suffix)) = .ok (payload, 1 + payload.length) :=
  heapVecU8_shortList_payload_model first payload suffix hp hs

example (first child : UInt8) (tail suffix : List UInt8) (e : DecodeError)
    (hp : first.toNat = 193 + tail.length) (hs : tail.length < 55)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    decodeVecU8Result (first :: ((child :: tail) ++ suffix)) = { error := e.code } :=
  heapVecU8_shortList_error_model first child tail suffix e hp hs he

/-- Contract checks keep arbitrary machine state, payload, suffix and placement. -/
example [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (p out : BitVec 64)
    (hp : first.toNat = 192 + payload.length) (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = heapPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: (payload ++ suffix)).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 380#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapU8EntryRegs s0 sf out
        (first :: (payload ++ suffix)).length payload.length suffix.length)
        (inputBytes p (first :: (payload ++ suffix)) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + 1#64) 1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 24 ∗ heapU8SavedRegs (s0.sp - 128#64) s0)) :=
  heapVecU8_shortList_enter s0 first payload suffix p out hp hn hs hb hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp
