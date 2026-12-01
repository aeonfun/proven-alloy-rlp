module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotSizedResult
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotNewMid

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Split the original432byte frame into the established base scratch and
exactly192 additional bytes; no original values are specified. -/
theorem tierCAllocator_slot_stack432 (s : State) :
    stackFrame s 432 = stackFrame s 240 ∗ memRegion (s.sp - 432#64) 192 := by
  simp only [stackFrame]
  rw [memRegion_split (s.sp - 432#64) 192 240 (by decide)]
  rw [show s.sp - 432#64 + 192#64 = s.sp - 240#64 by bv_omega]
  exact sepConj_comm _ _

/-- Reassemble all432bytes from the real recursive return; retain every
concrete ABI/model/count/claim/resource fact without weakening the result. -/
theorem tierCAllocatorSlotPostSized_of_extra192 [RlpTierCHeapPlaced]
    {h : HeapContext} {n : TierCFundingProfile} {sInit s0 sf : State} {inflight sc req : Nat}
    {γ : GhostName} {brkStart : BitVec 64} {b : MallocngBudget} {st : MallocngSt}
    {errno : BitVec 32} {Frame Q : SepProp}
    (hp : tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno
      (memRegion (s0.sp - 432#64) 192 ∗ Frame) sf Q) :
    tierCAllocatorSlotPostSized h n sInit s0 inflight sc req γ brkStart b st errno Frame 432 sf Q := by
  rcases hp with ⟨after, cg, idx, hSp, hCS, hProc, hLr, h0, hW, hI, hS, hCost, hCnt,
    hLM, hRes, hLen, hLower, hCl, hCg, hSc, hIdx, hClaim, hFit, hAct, hCon,
    hCover, hMapped, hByte, hReserve, hNo, hZero, hQ⟩
  refine ⟨after, cg, idx, hSp, hCS, hProc, hLr, h0, hW, hI, hS, hCost, hCnt,
    hLM, hRes, hLen, hLower, hCl, hCg, hSc, hIdx, hClaim, hFit, hAct, hCon,
    hCover, hMapped, hByte, hReserve, hNo, hZero, ?_⟩
  apply Entails.trans hQ
  rw [tierCAllocator_slot_stack432]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
