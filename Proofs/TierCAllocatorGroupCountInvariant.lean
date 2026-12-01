module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountAfterMeta
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorInflightRootCount
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSmallClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Internal post-metadata/count result, retaining exactly the original
machine facts and restoring the reviewed count/interval invariant at the same
budget. No reviewed Spec or outcome is changed. -/
def tierCAllocatorGroupCountedPost [RlpTierCHeapPlaced]
    (entry s : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivsf : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp) (sc : Nat) (useOld : BitVec 64)
    (sf : State) (Q : SepProp) : Prop :=
  ∃ after : MallocngSt, ∃ cnt : Nat,
        TierCAllocatorMetaCallerPreserved st after ∧ ivsf = dynamicRootRegions after ∧
        after.metaAreas.length ≤ 1 + (88 + 8 * b.peakCount) / 101 ∧
        after.groups = st.groups ∧ after.liveMap = st.liveMap ∧
        after.reservedMetas = s.readReg64 .x0 :: st.reservedMetas ∧
        MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
        MallocngCountIvsWF b ivsf after ∧
        (TierCSmallClaims st → TierCSmallClaims after ∧
          (ivsf.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost) ∧
        1 ≤ cnt ∧ cnt ≤ 32 ∧ cnt * slotStride sc ≤ 1048575 ∧
        (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) ∧
        (sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat) ∧
        (cnt = 1 → 9 ≤ sc) ∧ cnt = Cost.cntRaw sc useOld.toNat ∧
        sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ PureStatePres s sf ∧
        sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x19 = s.readReg64 .x0 ∧ sf.readReg64 .x2 = useOld ∧ sf.readReg64 .x4 = 4096#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧ sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r) ∧
        Q = (MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
          stackFrame entry 144 ∗ ((s.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
          ((entry.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)

/-- The actual metadata successor leaves all groups/live slots unchanged.
Together with the returned current WF and page bound, the proved inflight
forest bound restores the original interval limit, including during recursion. -/
theorem tierCAllocatorGroupCountPost_with_counts [RlpTierCHeapPlaced]
    {entry s sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Frame Q : SepProp} {sc : Nat} {useOld : BitVec 64}
    (hp : tierCAllocatorGroupCountPost entry s inflight γ brkStart b ivsf st errno Frame sc useOld sf Q)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6) :
    tierCAllocatorGroupCountedPost entry s inflight γ brkStart b ivsf st errno Frame sc useOld sf Q := by
  rcases hp with ⟨after, cnt, hStable, hIvs, hMeta, hGroups, hLive, hRes, hw, hTail⟩
  have hLiveCount : totalLiveCount after = totalLiveCount st := by
    simp only [totalLiveCount, hGroups]
  have hCountLe : totalLiveCount after ≤ b.liveCount := hLiveCount.symm ▸ hi.2.1
  have hLen := tierCAllocator_dynamic_roots_inflight_bound hw (by omega)
    (Nat.le_trans hCountLe hi.1) hMeta
  have hc : MallocngCountIvsWF b ivsf after :=
    ⟨hi.1, hCountLe, hIvs, hIvs.symm ▸ hLen, hMeta, hGroups.symm ▸ hi.2.2.2.2.2⟩
  have hSmall : TierCSmallClaims st → TierCSmallClaims after ∧
      (ivsf.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost := by
    intro hs
    have hsAfter : TierCSmallClaims after := by
      intro g hg hcl
      exact hs g (hGroups ▸ hg) hcl
    refine ⟨hsAfter, ?_⟩
    rw [hIvs]
    exact tierCSmallClaims_bytes hw (by omega) hsAfter
  exact ⟨after, cnt, hStable, hIvs, hMeta, hGroups, hLive, hRes, hw, hc, hSmall, hTail⟩

end CaseStudies.AlloyRlp.Proofs
