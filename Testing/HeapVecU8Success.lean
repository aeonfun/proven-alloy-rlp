module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8SuccessPost
import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCalleeShapes
import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib Proofs VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! Checks for the success-postcondition assembly and the three allocator callee shapes. All of
these are restricted statements about the reviewed contract, not checks of `DecodeVecU8Correct`. -/

-- The success frame's two nestings agree, so a caller may hold either.
example (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes payload : List UInt8) (data : BitVec 64)
    (width capacity length consumed : Nat) (budget : MallocngBudget) (s0 sf : State) :
    heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf =
      inputBytes m.input bytes ∗
        pointsToBytes m.output ((heapRecord data.toNat capacity
          ⟨payload, length, consumed, 0⟩).map UInt8.toBitVec) ∗
        h.iface.Block h.γ data (width * capacity) ∗
        pointsToBytes data (payload.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 payload.length)
          (width * capacity - payload.length) ∗
        memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
        heapLibraryData mpl ∗
        MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart budget
          h.dynamicIvs s0 sf :=
  heapSuccessFrame_flat h mpl m bytes payload data width capacity length consumed budget s0 sf

-- The success postcondition at the reviewed contract's own existential quantities.
example (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial payload : List UInt8) (data : BitVec 64)
    (width capacity length consumed : Nat) (budget : MallocngBudget)
    (hlen : payload.length = width * length) (hcount : length ≤ capacity)
    (hne : data ≠ 0#64) (halign : data.toNat % width = 0)
    (hnw : data.toNat + width * capacity ≤ 2^64) (hzero : length = 0 ↔ capacity = 0)
    (hcap : capacity ≠ 0) (hreq : width * capacity ≤ heapMaxRequest bytes.length)
    (hbudget : HeapBudgetPost h bytes.length (width * capacity) budget)
    {s0 sf : State} (hret : sf.readReg64 .x0 = 0#64)
    (hproc : MallocngProcPreserved s0 sf) :
    heapSuccessFrame h mpl m bytes payload data width capacity length consumed budget s0 sf ⊢
      (heapCallSpec mpl h (decoderArgs bytes) bytes initial width
        ⟨payload, length, consumed, 0⟩).post m s0 sf :=
  heap_success_post h mpl m bytes initial payload data width capacity length consumed budget
    hlen hcount hne halign hnw hzero hcap hreq hbudget hret hproc

-- An allocating call composed with cleanup: the decoder's real order.
example {s0 sm sf : State} (h1 : heapU8MallocCallee s0 sm) (h2 : heapU8FreeCallee sm sf) :
    heapU8FreeCallee s0 sf :=
  heapU8Callee_trans h1 h2

-- Repeated growth keeps the non-null conclusion the second `grow_one` checks.
example {s0 sm sf : State} (h1 : heapU8MallocCallee s0 sm) (h2 : heapU8MallocCallee sm sf) :
    heapU8MallocCallee s0 sf :=
  heapU8MallocCallee_trans h1 h2

-- The growth call's own request is never null, so the callee's non-null conclusion is not
-- contradicted by the request it is handed.
example (capacity : Nat) (hcap : capacity < 2^63) :
    BitVec.ofNat 64 (max (2 * capacity) 8) ≠ 0#64 :=
  heapVecU8_callee_entry_values capacity hcap

-- The reviewed environment and the sparse stock view agree, so an entry contract stated at the
-- stock address record supplies the reviewed contract's environment with no extra hypothesis.
example (mpl : MultiPlacement) (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : Arm64.State) :
    MallocngEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s =
      (MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp brkStart b ivs s :
        SepProp) :=
  heapAllocator_env_base_match mpl γ tp brkStart b ivs s

-- The nominal `base` field of the heap invariant carries no information, which is why the two
-- address records are interchangeable.
example (inflight : Nat) (base base' brkStart brk : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (h : MallocngWFInflight inflight base brkStart brk liveCost peakCost st) :
    MallocngWFInflight inflight base' brkStart brk liveCost peakCost st :=
  mallocngWFInflight_base_irrel inflight base base' brkStart brk liveCost peakCost st h

end CaseStudies.AlloyRlp
