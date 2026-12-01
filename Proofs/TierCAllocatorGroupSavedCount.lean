module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountAfterMeta
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupSavedMeta

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Original new-group prefix through every actual metadata path, full
metadata RET and complete count selection. Current concrete successor,
metadata ownership, scratch/errno, original reviewed reserves and exact
physical/mapping coverage survive. -/
theorem tierCAllocatorVm_group_saved_count [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (sc : Nat) (useOld : BitVec 64) (Frame : SepProp)
    (hUse : ∀ hU : sc < st.ctx.usageByClass.length, st.ctx.usageByClass[sc]'hU = useOld)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h22 : s0.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hsc : sc < 48) (h23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCGroupPrepPl26.base + 640#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
      (tierCGroupPrepPl26.base + 820#64) s0
      (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        stackFrame s0 144 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (fun sf Q => ∃ (prepared metaReturn : State) (ivsf : List (BitVec 64 × Nat)) (Qmeta : SepProp),
        let entryMeta := (prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
        TierCAllocatorGroupPreparedState s0 prepared ∧
        tierCAllocatorMetaInitializedPost entryMeta inflight γ brkStart b ivs st errno ivsf metaReturn Qmeta ∧
        tierCAllocatorGroupCountPost entryMeta metaReturn inflight γ brkStart b ivsf st errno
          (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
            (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ Frame) sc useOld sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  let other := (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
    (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗
    (tierCEnframeStoreAddrs.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
    (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ mallocngSmallCntTabBytes)
  have hRo : MallocngRoTablesA tierCEnframeStoreAddrs =
      ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ other) := by
    dsimp only [MallocngRoTablesA, MallocngRoTablesAt, other]; ac_rfl
  have hprefix := tierCAllocatorVm_group_saved_meta h n sInit s0 inflight γ brkStart b ivs st errno
    sc hsc h23 hw hi hinflight hbrkStart hpc hrun hsp hcl hf
    hcost hcount hsum hconserve hcover hmapped
  have hPre : (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
      stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame) =
      ((((s0.sp + 16#64) ↦₆₄ (s0.readReg64 .x19)) ∗ ((s0.sp + 24#64) ↦₆₄ (s0.readReg64 .x20)) ∗
        ((s0.sp + 80#64) ↦₆₄ (s0.readReg64 .x27)) ∗ ((s0.sp + 88#64) ↦₆₄ (s0.readReg64 .x28)) ∗
        (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes)) ∗
       (stackFrame s0 144 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))) ∗ (other ∗ Frame) := by
    rw [hRo]; dsimp only [tierCSlotExtraSaved]; ac_rfl
  apply SepWP.weaken_pre (Entails.of_eq hPre)
  refine heapVecU8_seq_frame hprefix (F := other ∗ Frame) ?_
  rintro sm Qm hpcm hrunm ⟨prepared, ivsf, Qmeta, hspp, hpermp, hprocp,
    _h19p, _h20p, h21p, h22p, h23p, h25p, _h28p, h24p, h27p, h26p, hvrp,
    hmeta, hcons, hcov, hmap, hstep, hQm⟩
  let entryMeta := (prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
  have hmeta' := hmeta
  rcases hmeta' with ⟨_after, _hstable, _hivs, _hmetaBound, _hgroups, _hlive, _hreserved,
    _hspMeta, hcsMeta, _hprocMeta, _hconsMeta, _hupMeta, _hnoMeta, _heMeta⟩
  rcases hcsMeta with ⟨_, _, h21m, h22m, h23m, h24m, _, _, h27m, _⟩
  change sm.readReg64 .x21 = prepared.readReg64 .x21 at h21m
  change sm.readReg64 .x22 = prepared.readReg64 .x22 at h22m
  change sm.readReg64 .x23 = prepared.readReg64 .x23 at h23m
  change sm.readReg64 .x24 = prepared.readReg64 .x24 at h24m
  change sm.readReg64 .x27 = prepared.readReg64 .x27 at h27m
  have hReorder : ((Qmeta ∗ tierCAllocatorGroupPreparedFrame s0) ∗ (other ∗ Frame)) =
      (Qmeta ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
          (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ Frame)) := by
    rw [hRo]; dsimp only [tierCAllocatorGroupPreparedFrame, tierCSlotExtraSaved]; ac_rfl
  apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQm) (Entails.of_eq hReorder))
  refine SepWP.mono (tierCAllocatorVm_group_count_after_meta entryMeta sm inflight γ brkStart b ivs ivsf st errno Qmeta
    (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
      (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ Frame) sc useOld hmeta hUse hsc hpcm hrunm
    (h22m.trans (h22p.trans h22)) (h21m.trans (h21p.trans h21))
    (h23m.trans h23p) (h24m.trans h24p) (h27m.trans h27p)) ?_
  intro sf Qf _ _ hpost
  obtain ⟨hmemf, hphysf⟩ := tierCAllocatorGroupCountPost_state hpost
  refine ⟨prepared, sm, ivsf, Qmeta, ⟨hspp, hprocp, hvrp, h25p, h26p, hpermp⟩, hmeta, hpost, ?_, ?_, ?_, ?_⟩
  · unfold physPlusRw at hcons ⊢; rw [hphysf, hmemf]; exact hcons
  · rw [hmemf]; exact hcov
  · rw [hmemf]; exact hmap
  · rw [hphysf]; exact hstep

end CaseStudies.AlloyRlp.Proofs
