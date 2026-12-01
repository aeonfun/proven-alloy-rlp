module

public import CaseStudies.AlloyRlp.Testing.StaleHeapVecU8BoundaryNecessity
public import ProofLib.Process.Core

/-! A finite memory and legal placement for the boundary diagnostic. All
decidable certificates use kernel reduction, including execution of the real
patched instructions. No instruction override or external hook is installed. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.BoundaryWitness
open Arm64 Arm64.Obj Arm64.Process ProofLib
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def witnessRho (s : String) : BitVec 64 :=
  BitVec.ofNat 64 (0x1000000 + (alloyRlpHeapMultiLib.data.map (·.sym)).idxOf s * 0x10000)

def witnessMpl : MultiPlacement :=
  { base := fun i => BitVec.ofNat 64 (0x100000 + i * 0x10000)
    ρ := witnessRho }


structure Segment where
  base : Nat
  bytes : List (BitVec 8)
  perm : Perm

def segmentCell (segs : List Segment) (a : Nat) : Option (Option Perm × BitVec 8) :=
  segs.findSome? fun sg =>
    if sg.base ≤ a ∧ a < sg.base + sg.bytes.length then
      some (some sg.perm, sg.bytes[a-sg.base]!)
    else none

def segmentMemory (segs : List Segment) : Memory := ⟨fun a => segmentCell segs a.toNat⟩

def witnessCodeSegments : List Segment := (List.range alloyRlpHeapMultiLib.blocks.length).map fun i =>
  ⟨(witnessMpl.base i).toNat, (alloyRlpHeapMultiLib.blockProgram witnessMpl i).code, .rx⟩

def witnessDataSegments : List Segment := (alloyRlpHeapMultiLib.data.filter fun d =>
  !heapAllocatorSymbols.contains d.sym).map fun d =>
  ⟨(witnessRho d.sym).toNat, alloyRlpHeapMultiLib.patchedData witnessMpl d, if d.readOnly then .ro else .rw⟩

def witnessCallerSegments : List Segment :=
  [⟨0x2000000, [0xc1#8, 0x01#8], .ro⟩,
   ⟨0x2001000, List.replicate 40 0#8, .rw⟩,
   ⟨0x2100000-8192, List.replicate 8192 0#8, .rw⟩,
   ⟨0x2200000-0xa4, List.replicate 4 0#8, .rw⟩,
   ⟨(witnessRho "__libc").toNat+3, [0#8], .rw⟩,
   ⟨(witnessRho "__libc").toNat+48, bytesLE 8 4096#64, .rw⟩]

def witnessOwnedSegments : List Segment := witnessDataSegments ++ witnessCallerSegments

def witnessSegments : List Segment := witnessCodeSegments ++ witnessOwnedSegments

def witnessMemory : Memory := segmentMemory witnessSegments

def witnessStart : State :=
  (({ mem := witnessMemory, pc := witnessMpl.base 12, sp := 0x2100000#64,
      tpidrEl0 := 0x2200000#64, physMemAvail := 2^40 } : State).writeReg64 .x0 0x2000000#64
    |>.writeReg64 .x1 2#64 |>.writeReg64 .x2 0x2001000#64)


theorem witness_placeable : alloyRlpHeapMultiLib.Placeable witnessMpl :=
  MultiPlacedLib.placeable_of_checkPlaceable (by decide +kernel)

theorem witness_fault : (runStepsPure 200 witnessStart).status =
    .Exception "permission fault" := by decide +kernel

/-- The fault is inside the extracted real malloc implementation, before a
return to the decoder. -/
theorem witness_fault_pc : (runStepsPure 200 witnessStart).pc =
    witnessMpl.base 49 + 0xe8#64 := by decide +kernel

end CaseStudies.AlloyRlp.Proofs.BoundaryWitness
