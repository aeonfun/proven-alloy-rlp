module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8Prefix
import CaseStudies.AlloyRlp.Proofs.HeapVecU8FallbackItem
import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs VerifiedLibraries.Mallocng

example : (List.range 10).map heapU8ErrorCode = [6, 3, 1, 2, 4, 7, 8, 9, 10, 11] := by decide

example : decodeVecU8Result ([201] ++ List.replicate 8 1 ++ [0]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([202] ++ List.replicate 8 1 ++ [129, 0]) =
    { error := 2 } := by decide
example : decodeVecU8Result ([209] ++ List.replicate 16 1 ++ [0]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([210] ++ List.replicate 16 1 ++ [129, 127]) =
    { error := 2 } := by decide
example : decodeVecU8Result ([225] ++ List.replicate 32 1 ++ [0]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([226] ++ List.replicate 32 1 ++ [129, 1]) =
    { error := 2 } := by decide
example : decodeVecU8Result ([248, 65] ++ List.replicate 64 1 ++ [0]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([248, 66] ++ List.replicate 64 1 ++ [129, 0]) =
    { error := 2 } := by decide
example : decodeVecU8Result ([248, 131] ++ List.replicate 130 1 ++ [129, 255]) =
    { error := 1 } := by decide

/-- Outside bytes must not complete an item truncated at the list boundary. -/
example : decodeVecU8Result ([201] ++ List.replicate 8 1 ++ [129, 255]) =
    { error := 1 } := by decide

example : decodeVecU8Result ([248, 65] ++ List.replicate 64 1 ++ [130, 128, 1]) =
    { error := 1 } := by decide
example : decodeVecU8Result ([248, 67] ++ List.replicate 64 1 ++ [130, 128, 1]) =
    { error := 6 } := by decide
example : decodeVecU8Result ([248, 65] ++ List.replicate 64 1 ++ [192, 255]) =
    { error := 9 } := by decide
example : decodeVecU8Result ([248, 65] ++ List.replicate 64 1 ++ [184, 0]) =
    { error := 1 } := by decide
example : decodeVecU8Result ([248, 66] ++ List.replicate 64 1 ++ [184, 0]) =
    { error := 3 } := by decide
example : decodeVecU8Result ([248, 66] ++ List.replicate 64 1 ++ [184, 1]) =
    { error := 4 } := by decide

/-- Cleanup charges capacity, regardless of how few bytes were initialized. -/
example : mallocngFreeBudget false 256
    (heapU8GrowthBudget (mallocngAllocBudget true 8 mallocngZeroBudget) 8
      [16, 32, 64, 128, 256]) = ⟨0, 131072, 0, 2⟩ := by decide

example : decodeVecU8Result ([249, 1, 129] ++
    heapU8WireList ((List.range 256).map UInt8.ofNat) ++ [0]) =
      { error := 3 } := by decide

example (values rest : List UInt8) :
    decodeUIntItems 1 (heapU8WireList values ++ 0 :: rest).length
      (heapU8WireList values ++ 0 :: rest) = .error (.header .leadingZero) := by
  apply heapU8WireList_error_append
  simp [decodeUIntItems, decodeUInt, decodeBytes, decodeHeader,
    Except.mapError, Except.bind, Bind.bind]

example (values rest : List UInt8) (second : UInt8) (hs : second.toNat < 128) :
    decodeUIntItems 1 (heapU8WireList values ++ 129 :: second :: rest).length
      (heapU8WireList values ++ 129 :: second :: rest) =
        .error (.header .nonCanonicalSingleByte) := by
  apply heapU8WireList_error_append
  simp [decodeUIntItems, decodeUInt, decodeBytes, decodeHeader, hs,
    Except.mapError, Except.bind, Bind.bind]

example [RlpHeapPlaced] (s0 : State) (cursor data : BitVec 64)
    (capacity length : Nat) (rest : List UInt8)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp cursor data capacity length (0 :: rest).length ∗
        pointsToBytesRO cursor ((0 :: rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data capacity length (0 :: rest).length ∗
          pointsToBytesRO cursor ((0 :: rest).map UInt8.toBitVec))) :=
  heapVecU8_item_zero_error s0 cursor data capacity length rest hpc hrun hsp

example [RlpHeapPlaced] (s0 : State) (cursor : BitVec 64)
    (hpc : s0.pc = heapPl12.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 260#64) s0
      (heapU8LoopLocals s0.sp cursor 1#64 0 0 1)
      (sepPost (fun sf =>
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp cursor 1#64 0 0 1)) :=
  heapVecU8_cleanup_empty s0 cursor 1#64 0 1 hpc hrun hsp

/-- All errors, arbitrary initialized length and live capacity, through the
real helper where needed, reach stock free with the original allocation. -/
example [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 43) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = heapPl12.base + 724#64 ∧
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 index) ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail))) :=
  heapVecU8_error_to_free s0 first tail p data capacity length e he hp hc hb hfit
    hpc hrun hsp hcl hfp hx8 hx19

end CaseStudies.AlloyRlp
