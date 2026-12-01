module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEmptyBase
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotSingletonBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Concrete returning alloc_slot result used by the recursive machine proof.
The original scratch is returned in full, and original reviewed accounting is
retained. This is an internal execution post, not a new public contract. -/
def tierCAllocatorSlotPost [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State) (inflight sc req : Nat)
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp) (sf : State) (Q : SepProp) : Prop :=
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
    (Q ⊢ stackFrame s0 240 ∗
      MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗
      ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)

/-- Normalize the real group full-return post to its original slot caller:
compose process/vector preservation, recover every callee-saved register,
and merge all twelve saved words with the returned144byte scratch. -/
theorem tierCAllocatorSlotPost_of_base [RlpTierCHeapPlaced]
    {h : HeapContext} {n : TierCFundingProfile} {sInit s0 sg sf : State} {inflight sc req : Nat}
    {γ : GhostName} {brkStart : BitVec 64} {b : MallocngBudget} {st : MallocngSt}
    {errno : BitVec 32} {Frame Q : SepProp}
    (hspg : sg.sp = s0.sp - 96#64) (hpspg : PureStatePres s0 sg)
    (hPerm : sg.mem.perm = s0.mem.perm)
    (hp : tierCAllocatorGroupBasePost h n sInit s0 sg inflight γ brkStart b st errno sc req Frame sf Q) :
    tierCAllocatorSlotPost h n sInit s0 inflight sc req γ brkStart b st errno Frame sf Q := by
  rcases hp with ⟨after, cg, hsp, hproc, hvec, h0, hlr, hregs, hw, hi, hs,
    hCost, hCount, hLive, hRes, hcg, hsc, hslots, hfit, hclaim, hActive,
    hLen, hLower, hCl, hConserve, hCover, hMapped, hBytes, hReserve, hNo, hZero, hQ⟩
  have hCS : CalleeSavedPreserved s0 sf := by
    refine ⟨hregs .x19 (by simp), hregs .x20 (by simp), hregs .x21 (by simp),
      hregs .x22 (by simp), hregs .x23 (by simp), hregs .x24 (by simp),
      hregs .x25 (by simp), hregs .x26 (by simp), hregs .x27 (by simp),
      hregs .x28 (by simp), hregs .x29 (by simp), hvec.trans hpspg.2.2⟩
  refine ⟨after, cg, 0, hsp, hCS, MallocngProcPreserved.trans hpspg.1 hproc,
    hlr, h0, hw, hi, hs, hCost, hCount, hLive, hRes, hLen, hLower, hCl,
    hcg, hsc, by decide, ⟨hslots, hclaim hslots⟩, hfit, hActive,
    hConserve, hCover, hMapped, hBytes, hReserve,
    mallocngNoOrphanMappings_congr_perm rfl rfl hPerm rfl hNo, hZero, ?_⟩
  apply Entails.trans hQ
  have hStack : stackFrame s0 240 = stackFrameAt s0.sp 96 ∗ stackFrame sg 144 := by
    rw [show stackFrame s0 240 = stackFrameAt s0.sp 240 by
      rw [stackFrameAt_eq_memRegion s0.sp 240 (by decide)]]
    rw [show (240 : Nat) = 96 + 144 by rfl, stackFrameAt_split s0.sp 96 144]
    rw [stackFrameAt_eq_memRegion (s0.sp - 96#64) 144 (by decide)]
    simp only [stackFrame, hspg]
  rw [hStack, hpspg.1.2.2.1]
  apply Entails.trans (sepConj_mono_left (saved12_entails_stackFrame96 _ _ _ _ _ _ _ _ _ _ _ _ _))
  sep_entail

end CaseStudies.AlloyRlp.Proofs
