module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotNew19

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The same concrete internal slot result with all caller scratch exposed.
The scratch size describes owned memory, not a new public precondition. -/
def tierCAllocatorSlotPostSized [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State) (inflight sc req : Nat)
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp) (scratch : Nat) (sf : State) (Q : SepProp) : Prop :=
  ∃ after : MallocngSt, ∃ cg : GroupDesc, ∃ idx : Nat,
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.readReg64 .x0 = BitVec.ofNat 64 idx ∧
    MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
    MallocngCountIvsWF b (dynamicRootRegions after) after ∧ TierCSmallClaims after ∧
    totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
    after.liveMap = st.liveMap ∧ after.reservedMetas = st.reservedMetas ∧
    after.ctx.active.length = st.ctx.active.length ∧
    (∀ k, k < sc → ∀ hk1 : k < after.ctx.active.length, ∀ hk0 : k < st.ctx.active.length,
      after.ctx.active[k]'hk1 = st.ctx.active[k]'hk0) ∧
    totalClaimedSlots after = totalClaimedSlots st + 1 ∧
    cg ∈ after.groups ∧ cg.sc = sc ∧ idx < 32 ∧
    (∃ hi : idx < cg.slots.length, cg.slots[idx]'hi = .claimed) ∧ req + 4 ≤ cg.stride ∧
    (∀ ha : sc < after.ctx.active.length, after.ctx.active[sc]'ha = cg.metaPtr) ∧
    physPlusRw sf = physPlusRw sInit ∧
    HeapRwCover sInit.mem sf.mem (dynamicRootRegions after) ∧
    (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ dynamicRootRegions after) a) ∧
    ((dynamicRootRegions after).map Prod.snd).sum ≤ tierCFundingFootprint h n ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
    MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions after) s0.mem sf.mem ∧
    (cg.isMmapped = true → ∀ a, InRegion (cg.slotStart idx) cg.stride a → after.byteVal a = 0#8) ∧
    (Q ⊢ stackFrame s0 scratch ∗
      MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗
      ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)

/-- Split the original336byte frame into the established base scratch and
exactly96 additional bytes; no original values are specified. -/
theorem tierCAllocator_slot_stack336 (s : State) :
    stackFrame s 336 = stackFrame s 240 ∗ memRegion (s.sp - 336#64) 96 := by
  simp only [stackFrame]
  rw [memRegion_split (s.sp - 336#64) 96 240 (by decide)]
  rw [show s.sp - 336#64 + 96#64 = s.sp - 240#64 by bv_omega]
  exact sepConj_comm _ _

/-- Reassemble all336bytes from the real recursive return; retain every
concrete ABI/model/count/claim/resource fact without weakening the result. -/
theorem tierCAllocatorSlotPostSized_of_extra96 [RlpTierCHeapPlaced]
    {h : HeapContext} {n : TierCFundingProfile} {sInit s0 sf : State} {inflight sc req : Nat}
    {γ : GhostName} {brkStart : BitVec 64} {b : MallocngBudget} {st : MallocngSt}
    {errno : BitVec 32} {Frame Q : SepProp}
    (hp : tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno
      (memRegion (s0.sp - 336#64) 96 ∗ Frame) sf Q) :
    tierCAllocatorSlotPostSized h n sInit s0 inflight sc req γ brkStart b st errno Frame 336 sf Q := by
  rcases hp with ⟨after, cg, idx, hSp, hCS, hProc, hLr, h0, hW, hI, hS, hCost, hCnt,
    hLM, hRes, hLen, hLower, hCl, hCg, hSc, hIdx, hClaim, hFit, hAct, hCon,
    hCover, hMapped, hByte, hReserve, hNo, hZero, hQ⟩
  refine ⟨after, cg, idx, hSp, hCS, hProc, hLr, h0, hW, hI, hS, hCost, hCnt,
    hLM, hRes, hLen, hLower, hCl, hCg, hSc, hIdx, hClaim, hFit, hAct, hCon,
    hCover, hMapped, hByte, hReserve, hNo, hZero, ?_⟩
  apply Entails.trans hQ
  rw [tierCAllocator_slot_stack336]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
