module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootCountIvs
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootFinish
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootAccounting
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7
import VerifiedLibraries.Mallocng.Proofs.LiveUserBandHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Complete actual root branch with the reviewed current CountIvs invariant
restored at the same budget. The usage register is the actual current class
load; recursive inflight slots are counted without enlarging the reviewed
interval or class bounds. All exact machine/ownership/resource facts from the
complete root proof are retained. -/
theorem tierCAllocatorVm_group_root_complete_count [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s : State)
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart m : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (F : SepProp)
    (hw : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6)
    (hUse : s.readReg64 .x2 = st.ctx.usageByClass.getD sc 0#64)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hRes : st.reservedMetas = m :: st.reservedMetas.tail)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hgt : 2048 < cnt * slotStride sc + 16) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hCnt : cnt = Cost.cntSel sc (s.readReg64 .x2).toNat)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (hsp : s.sp = sOrig.sp - 96#64) (hal : s.spAligned = true)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64) (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
    (hx19 : s.readReg64 .x19 = m)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
       stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
       tierCGroupSaved sOrig ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F)
      (fun sf Q => ∃ unmap bounces seq cntf len mb actB,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        let after := tierCRootGroupSt st1 m mb sc (cntf - 1) (len / 4096) actB
        let cg := tierCRootGroup m mb sc (cntf - 1) (len / 4096) actB
        MallocngCountIvsWF b (dynamicRootRegions after) after ∧
        (RootMmapParamsOk sc cntf len ∧ len ≤ Cost.rootBytesAt sc (s.readReg64 .x2).toNat ∧
        sf.sp = sOrig.sp ∧ sf.brk = s.brk ∧ MallocngProcPreserved s sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .lr = sOrig.readReg64 .lr ∧
        (∀ r ∈ [.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29],
          sf.readReg64 r = sOrig.readReg64 r) ∧
        calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.physMemAvail = s.physMemAvail - len ∧ physPlusRw sf = physPlusRw sInit ∧
        MallocngMappedDelta 1 len s.mem sf.mem ∧ HeapRwUpgrade s.mem sf.mem ivs ∧
        MallocngNoOrphanMappings ivs (dynamicRootRegions after) s.mem sf.mem ∧
        (dynamicRootRegions after).length = ivs.length + 1 ∧
        ((dynamicRootRegions after).map Prod.snd).sum = (ivs.map Prod.snd).sum + len ∧
        MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
        totalLiveEffCost after = totalLiveEffCost st ∧ totalLiveCount after = totalLiveCount st ∧
        after.reservedMetas = st.reservedMetas.tail ∧
        (∀ U, (s.readReg64 .x2).toNat ≤ U → Cost.GroupsGrpBound U st.groups →
          Cost.GroupsGrpBound U after.groups) ∧
        cg ∈ after.groups ∧ 0 < cg.slots.length ∧
        req + 4 ≤ cg.stride ∧ cg.slots[0]'(by simp [cg, tierCRootGroup, newGroupSlots]) = .claimed ∧
        (∀ a, InRegion (cg.slotStart 0) cg.stride a → after.byteVal a = 0#8) ∧
        8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
        (Q ⊢ tierCGroupSaved sOrig ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
          stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F)))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_group_root_complete h n sInit sOrig s inflight sc req cnt γ brkStart m b
    ivs st errno F hw hi hAct0 hRes hsc hReq hlo hhi hgt hprod h25 hCnt hpc hrun hsp hal
    hx0 hx4 hx6 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨unmap, bounces, seq, cntf, len, mb, actB, hpost⟩
  have hp := hpost
  rcases hp with ⟨hOk, hLen, _, hbrk, _, _, _, _, _, _, _, _, _, _, _, _, hwAfter, _⟩
  let st1 := tierCGroupBookkeepingSt st unmap bounces seq
  let after := tierCRootGroupSt st1 m mb sc (cntf - 1) (len / 4096) actB
  have hwAfter0 : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost after :=
    hbrk ▸ hwAfter
  have hReserved : st.reservedMetas ≠ [] := by rw [hRes]; simp
  have hwBook : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st1 :=
    tierCGroupBookkeepingSt_wf hw hReserved unmap bounces seq hwAfter0.ctx_lens.2.2.1
      hwAfter0.ctx_lens.2.2.2.1 hwAfter0.bounces_wf
  have hMapEq : (len / 4096) * 4096 = len := Nat.div_mul_cancel hOk.2.2.2.1
  have hiAfter := tierCRootGroupSt_countIvs hwBook hwAfter0
    (tierCGroupBookkeepingSt_countIvs hi unmap bounces seq) hsc hinflight hAct0
    (by
      rw [hMapEq]
      change len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass.getD sc 0#64).toNat
      rw [← hUse]
      exact hLen)
  exact ⟨unmap, bounces, seq, cntf, len, mb, actB, hiAfter, hpost⟩

end CaseStudies.AlloyRlp.Proofs
