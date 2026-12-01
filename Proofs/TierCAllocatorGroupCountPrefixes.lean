module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountInvariant
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPrepareCount
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupSavedCount

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every actual metadata path/count decision retains the same reviewed
CountIvs at the returned concrete successor, with all original resource facts. -/
theorem tierCAllocatorVm_group_prepare_counted [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (sc : Nat) (useOld : BitVec 64) (Frame : SepProp) (u19 u20 u27 u28 : BitVec 64)
    (hUse : ∀ hU : sc < st.ctx.usageByClass.length, st.ctx.usageByClass[sc]'hU = useOld)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h22 : s0.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hsc : sc < 48) (h23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCGroupPrepPl26.base + 632#64) (hrun : s0.status = .Running)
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
      (tierCSlotExtraSaved s0.sp u19 u20 u27 u28 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        stackFrame s0 144 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)
      (fun sf Q => ∃ (prepared metaReturn : State) (ivsf : List (BitVec 64 × Nat)) (Qmeta : SepProp),
        let entryMeta := (prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
        TierCAllocatorGroupPreparedState s0 prepared ∧
        tierCAllocatorMetaInitializedPost entryMeta inflight γ brkStart b ivs st errno ivsf metaReturn Qmeta ∧
        tierCAllocatorGroupCountedPost entryMeta metaReturn inflight γ brkStart b ivsf st errno
          (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
            (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ Frame) sc useOld sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  refine SepWP.mono (tierCAllocatorVm_group_prepare_count h n sInit s0 inflight γ brkStart b ivs st errno
    sc useOld Frame u19 u20 u27 u28 hUse h21 h22 hsc h23 hw hi (by omega) hbrkStart hpc hrun hsp hcl hf
    hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨prepared, metaReturn, ivsf, Qmeta, hPrepared, hMeta, hCount, hTail⟩
  exact ⟨prepared, metaReturn, ivsf, Qmeta, hPrepared, hMeta,
    tierCAllocatorGroupCountPost_with_counts hCount hi hinflight, hTail⟩

/-- Every actual metadata path/count decision retains the same reviewed
CountIvs at the returned concrete successor, with all original resource facts. -/
theorem tierCAllocatorVm_group_saved_counted [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (sc : Nat) (useOld : BitVec 64) (Frame : SepProp)
    (hUse : ∀ hU : sc < st.ctx.usageByClass.length, st.ctx.usageByClass[sc]'hU = useOld)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h22 : s0.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hsc : sc < 48) (h23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 6)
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
        tierCAllocatorGroupCountedPost entryMeta metaReturn inflight γ brkStart b ivsf st errno
          (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
            (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ Frame) sc useOld sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  refine SepWP.mono (tierCAllocatorVm_group_saved_count h n sInit s0 inflight γ brkStart b ivs st errno
    sc useOld Frame hUse h21 h22 hsc h23 hw hi (by omega) hbrkStart hpc hrun hsp hcl hf
    hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨prepared, metaReturn, ivsf, Qmeta, hPrepared, hMeta, hCount, hTail⟩
  exact ⟨prepared, metaReturn, ivsf, Qmeta, hPrepared, hMeta,
    tierCAllocatorGroupCountPost_with_counts hCount hi hinflight, hTail⟩

/-- Reconstruct the original caller stack/process/vector/request/table state
at the actual count cutpoint. These facts were established by the real prefix
and metadata ABI; none is assumed at the eventual public boundary. -/
theorem tierCAllocatorGroupCountedPost_state [RlpTierCHeapPlaced]
    {s0 prepared sm sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Qmeta Frame Q : SepProp} {sc : Nat} {useOld : BitVec 64}
    (hp : TierCAllocatorGroupPreparedState s0 prepared)
    (hm : tierCAllocatorMetaInitializedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
      inflight γ brkStart b ivs st errno ivsf sm Qmeta)
    (hc : tierCAllocatorGroupCountedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
      sm inflight γ brkStart b ivsf st errno Frame sc useOld sf Q) :
    sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses := by
  rcases hm with ⟨_, _, _, _, _, _, _, hspMeta, hCSMeta, hPMeta, _⟩
  change sm.sp = prepared.sp at hspMeta
  change MallocngProcPreserved prepared sm at hPMeta
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hspCount, _, hPCount, _, _, _, _, _, _, _, _, _, _, _, hRegs, _⟩
  have h25Meta : sm.readReg64 .x25 = prepared.readReg64 .x25 := hCSMeta.2.2.2.2.2.2.1
  have h26Meta : sm.readReg64 .x26 = prepared.readReg64 .x26 := hCSMeta.2.2.2.2.2.2.2.1
  have hVMeta : calleeSavedVRegs sm = calleeSavedVRegs prepared := hCSMeta.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hspCount.trans (hspMeta.trans hp.1),
    MallocngProcPreserved.trans hp.2.1 (MallocngProcPreserved.trans hPMeta hPCount.1),
    hPCount.2.2.trans (hVMeta.trans hp.2.2.1), ?_, ?_⟩
  · exact (hRegs .x25 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (h25Meta.trans hp.2.2.2.1)
  · exact (hRegs .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (h26Meta.trans hp.2.2.2.2.1)

end CaseStudies.AlloyRlp.Proofs
