module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Return

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs VerifiedLibraries.Mallocng

example : heapRecord 4096 8 ⟨[0, 127, 128, 255], 4, 7, 0⟩ =
    [0, 16, 0, 0, 0, 0, 0, 0,
     4, 0, 0, 0, 0, 0, 0, 0,
     8, 0, 0, 0, 0, 0, 0, 0,
     7, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0] := by decide

example : decodeVecU8Result [198, 128, 127, 129, 128, 129, 255, 0, 255] =
    ⟨[0, 127, 128, 255], 4, 7, 0⟩ := by decide

example : decodeVecU8Result [198, 128, 127, 129, 128, 129, 255] =
    ⟨[0, 127, 128, 255], 4, 7, 0⟩ := by decide

example : decodeVecU8Result [194, 128, 0] = { error := 3 } := by decide

example : decodeVecU8Result [195, 128, 129, 127] = { error := 2 } := by decide

example : decodeVecU8Result [194, 128, 129, 255] = { error := 1 } := by decide

/-- Exercise the actual loop-to-return contract with every successful item
form, an arbitrary previously initialized prefix and arbitrary spare capacity.
The suffix length is independent of the six-byte list payload. -/
example [RlpHeapPlaced] (entry s0 : State) (existing : List UInt8)
    (p out data : BitVec 64) (capacity total suffix : Nat)
    (hroom : existing.length + 4 ≤ capacity) (hcap : capacity < 2^63)
    (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx2 : s0.readReg64 .x2 = out)
    (hx8 : s0.readReg64 .x8 = 6#64)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 suffix)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 existing.length)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU8LoopLocals s0.sp p data capacity existing.length 6 ∗
        pointsToBytesRO p (([128, 127, 129, 128, 129, 255] : List UInt8).map UInt8.toBitVec) ∗
        pointsToBytes data (existing.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 existing.length) (capacity - existing.length) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 128#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗
          pointsToBytesRO p (([128, 127, 129, 128, 129, 255] : List UInt8).map UInt8.toBitVec) ∗
          pointsToBytes data ((existing ++ [0, 127, 128, 255]).map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 (existing.length + 4))
            (capacity - (existing.length + 4)) ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨existing ++ [0, 127, 128, 255], existing.length + 4,
              total - suffix, 0⟩).map UInt8.toBitVec))) :=
  heapVecU8_loop_return entry s0 [128, 127, 129, 128, 129, 255]
    [0, 127, 128, 255] existing p out data capacity total suffix
    (by decide) (by decide) hroom hcap (by decide) hcount hpc hrun hsp hcl
    hx1 hx2 hx8 hx20 hx21 hx25 hx26 hx27 hx28 hv

end CaseStudies.AlloyRlp
