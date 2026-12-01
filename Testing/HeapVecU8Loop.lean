module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Canonical

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs

example : heapU8Wire 0 = [128] := by decide
example : heapU8Wire 1 = [1] := by decide
example : heapU8Wire 127 = [127] := by decide
example : heapU8Wire 128 = [129, 128] := by decide
example : heapU8Wire 255 = [129, 255] := by decide
example : heapU8WireList [0, 127, 128, 255] = [128, 127, 129, 128, 129, 255] := by decide
example : decodeUIntItems 1 6 [128, 127, 129, 128, 129, 255] = .ok [0, 127, 128, 255] := by decide
example : decodeUIntItems 1 2 [129, 128] = .ok [128] := by decide
example : decodeUIntItems 1 1 [0] = .error (.header .leadingZero) := by decide
example : decodeUIntItems 1 3 [1, 129, 127] = .error (.header .nonCanonicalSingleByte) := by decide
example : decodeUIntItems 1 1 [129] = .error (.header .inputTooShort) := by decide
example : decodeUIntItems 1 2 [1, 129] = .error (.header .inputTooShort) := by decide
example : (heapU8WireList ((List.range 256).map UInt8.ofNat)).length = 384 := by decide
example : decodeUIntItems 1 384 (heapU8WireList ((List.range 256).map UInt8.ofNat)) =
    .ok (List.range 256) := by decide

example (value : UInt8) (suffix : List UInt8) :
    decodeUInt 1 (heapU8Wire value ++ suffix) =
      .ok (value.toNat, (heapU8Wire value).length) :=
  heapU8Wire_decode value suffix

example (bytes values : List UInt8)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat)) :
    bytes = heapU8WireList values :=
  heap_u8_items_canonical bytes values ho

example [RlpHeapPlaced] (bytes values : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hroom : length + values.length ≤ capacity)
    (hcap : capacity < 2^64) (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 576#64) s0
      (heapU8LoopLocals s0.sp p data capacity length bytes.length ∗
        pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) values.length)
      (sepPost (fun sf =>
        sf.readReg64 .x21 = BitVec.ofNat 64 (length + values.length) ∧ heapU8ItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 bytes.length)
          data capacity (length + values.length) 0 ∗
          pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))) :=
  heapVecU8_loop_of_decode bytes values p data capacity length s0 ho hne hroom hcap hb
    hpc hrun hsp hcl hx8 hx21

end CaseStudies.AlloyRlp
