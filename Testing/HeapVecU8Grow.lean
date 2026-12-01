module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocRequests
import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget
import CaseStudies.AlloyRlp.Proofs.HeapVecU8ItemGrow

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs VerifiedLibraries.Mallocng

example : heapU8PushCapacity 0 0 = 8 := by decide
example : heapU8PushCapacity 8 8 = 16 := by decide
example : heapU8PushCapacity 16 16 = 32 := by decide
example : heapU8PushCapacity (2^62 - 1) (2^62 - 1) = 2^63 - 2 := by decide

example : mallocngAllocBudget true 8 mallocngZeroBudget = ⟨65536, 65536, 1, 1⟩ := by decide
example : mallocngReallocBudget true (some (8, [0, 127, 128, 255])) 16
    ⟨65536, 65536, 1, 1⟩ = ⟨65536, 131072, 1, 2⟩ := by decide
example : mallocngReallocBudget true (some (65536, [])) 131072
    ⟨65536, 131072, 1, 2⟩ = ⟨131072, 196608, 1, 2⟩ := by decide
example : mallocngFreeBudget false 131072 ⟨131072, 196608, 1, 2⟩ =
    ⟨0, 196608, 0, 2⟩ := by decide

example : heapU8GrowthBudget (mallocngAllocBudget true 8 mallocngZeroBudget) 8
    [16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072] =
    ⟨131072, 196608, 1, 2⟩ := by decide

/-- Other caller allocations and larger historical peaks are retained. -/
example : mallocngFreeBudget false 131072
    (heapU8GrowthBudget (mallocngAllocBudget true 8 ⟨1048576, 3145728, 5, 7⟩) 8
      [16, 32, 65536, 131072]) = ⟨1048576, 3145728, 5, 7⟩ := by decide

example (h : HeapContext) (n request : Nat) (requests : List Nat)
    (hp : 0 < request) (hr : request ≤ heapMaxRequest n)
    (hrs : ∀ r ∈ requests, 0 < r ∧ r ≤ heapMaxRequest n) :
    HeapBudgetPost h n 0
      (mallocngFreeBudget false (heapU8LastRequest request requests)
        (heapU8GrowthBudget (mallocngAllocBudget true request h.budget) request requests)) :=
  heapBudgetPost_growths_free h n request requests hp hr hrs

/-- The actual first-allocation path, including the executed marker, stops
exactly at stock malloc. No allocator contract is assumed by this check. -/
example [RlpHeapPlaced] (s0 : State) (out : BitVec 64)
    (hpc : s0.pc = heapPl66.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = 8#64) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (heapMpl.base 44) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = heapPl66.base + 100#64 ∧ sf.readReg64 .x0 = 8#64 ∧
        sf.readReg64 .x19 = 8#64 ∧ sf.readReg64 .x20 = out ∧ heapU8GrowStable s0 sf)
        (memRegion out 24 ∗ heapU8FinishSaved (s0.sp - 32#64) s0)) :=
  heapVecU8_finish_to_malloc s0 out 8 (by decide) (by decide)
    hpc hrun hsp hcl hx0 hx1 hx3

/-- Repeated growth uses the same stock realloc path at arbitrary capacities. -/
example [RlpHeapPlaced] (s0 : State) (out data : BitVec 64)
    (oldCapacity capacity : Nat) (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hpc : s0.pc = heapPl66.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (heapMpl.base 52) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = heapPl66.base + 44#64 ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
        heapU8GrowStable s0 sf)
        (memRegion out 24 ∗ heapU8FinishSaved (s0.sp - 32#64) s0)) :=
  heapVecU8_finish_to_realloc s0 out data oldCapacity capacity hold holdb hpos hcap
    hpc hrun hsp hcl hx0 hx1 hx2 hx3

/-- At a full buffer, every canonical item goes to growth without writing a
byte. The arbitrary capacity includes both zero and every later full vector. -/
example [RlpHeapPlaced] (value : UInt8) (rest : List UInt8)
    (p data : BitVec 64) (capacity : Nat) (s0 : State)
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 340#64) s0
      (heapU8LoopLocals s0.sp p data capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 value.toNat ∧ heapU8ItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
          data capacity capacity rest.length ∗
          pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec))) :=
  heapVecU8_item_grow value rest p data capacity s0 hb hpc hrun hsp hx8 hx21

/-- Returning from growth on the last item reaches the success cutpoint and
stores exactly that pending item, without consuming a second wire item. -/
example [RlpHeapPlaced] (s0 : State) (value : UInt8)
    (cursor data : BitVec 64) (capacity length : Nat)
    (hpc : s0.pc = heapPl12.base + 348#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 value.toNat) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 576#64) s0
      (heapU8LoopLocals s0.sp cursor data capacity length 0 ∗
        memRegion (data + BitVec.ofNat 64 length) 1)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = 0#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (length + 1) ∧
        heapU8ItemStable
          ((s0.writeReg64 .x1 (s0.readReg64 .x23)).writeReg64 .x2
            (s0.readReg64 .x22)) sf)
        (heapU8LoopLocals s0.sp cursor data capacity (length + 1) 0 ∗
          pointsToBytes (data + BitVec.ofNat 64 length) [value.toBitVec])) :=
  heapVecU8_grow_push s0 value cursor data capacity length 0 (by decide)
    hpc hrun hsp hx21 hx24

end CaseStudies.AlloyRlp
