module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountedMid

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original metadata preparation/count execution and complete classes14..19
root/nested recursion through full return, retaining deeper arbitrary scratch.
All facts follow from actual machine blocks and current concrete ownership. -/
theorem tierCAllocatorVm_group_prefixes_mid [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit sOrig s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (sc req : Nat) (Frame : SepProp)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h22 : s0.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (h23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (h25 : s0.readReg64 .x25 = BitVec.ofNat 64 req)
    (hge14 : 14 ≤ sc) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hAct0 : ∀ ha : sc < st.ctx.active.length, st.ctx.active[sc]'ha = 0#64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 3) (hSmall : TierCSmallClaims st)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCGroupPrepPl26.base + 632#64 ∨ s0.pc = tierCGroupPrepPl26.base + 640#64)
    (hrun : s0.status = .Running) (hal : s0.spAligned = true)
    (hsp : s0.sp = sOrig.sp - 96#64)
    (h19 : s0.readReg64 .x19 = sOrig.readReg64 .x19)
    (h20 : s0.readReg64 .x20 = sOrig.readReg64 .x20)
    (h27 : s0.readReg64 .x27 = sOrig.readReg64 .x27)
    (h28 : s0.readReg64 .x28 = sOrig.readReg64 .x28)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
      (sOrig.readReg64 .lr) s0
      (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        stackFrame s0 144 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        tierCGroupSaved8 sOrig ∗ tierCGroupMidScratch s0 ∗ Frame)
      (tierCAllocatorGroupBasePost h n sInit sOrig s0 inflight γ brkStart b st errno sc req (tierCGroupMidScratch s0 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hUse : ∀ hU : sc < st.ctx.usageByClass.length,
      st.ctx.usageByClass[sc]'hU = st.ctx.usageByClass.getD sc 0#64 := by
    intro hU
    simp only [List.getD, List.getElem?_eq_getElem hU, Option.getD_some]
  let Post := fun sf Q => ∃ (prepared metaReturn : State) (ivsf : List (BitVec 64 × Nat)) (Qmeta : SepProp),
    let entryMeta := (prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
    TierCAllocatorGroupPreparedState s0 prepared ∧
    tierCAllocatorMetaInitializedPost entryMeta inflight γ brkStart b ivs st errno ivsf metaReturn Qmeta ∧
    tierCAllocatorGroupCountedPost entryMeta metaReturn inflight γ brkStart b ivsf st errno
      (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ tierCGroupSaved8 sOrig ∗ tierCGroupMidScratch s0 ∗ Frame)
      sc (st.ctx.usageByClass.getD sc 0#64) sf Q ∧
    physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
    (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail
  have hPrefix : SepWP (tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
      (tierCGroupPrepPl26.base + 820#64) s0
      (tierCSlotExtraSaved s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        stackFrame s0 144 ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        tierCGroupSaved8 sOrig ∗ tierCGroupMidScratch s0 ∗ Frame)
      Post := by
    rcases hpc with hpc | hpc
    · exact tierCAllocatorVm_group_prepare_counted h n sInit s0 inflight γ brkStart b ivs st errno
        sc (st.ctx.usageByClass.getD sc 0#64) (tierCGroupSaved8 sOrig ∗ tierCGroupMidScratch s0 ∗ Frame)
        (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x27) (s0.readReg64 .x28)
        hUse h21 h22 hsc h23 hw hi (by omega) hbrkStart hpc hrun hal hcl hf hcost hcount hsum
        hconserve hcover hmapped
    · exact tierCAllocatorVm_group_saved_counted h n sInit s0 inflight γ brkStart b ivs st errno
        sc (st.ctx.usageByClass.getD sc 0#64) (tierCGroupSaved8 sOrig ∗ tierCGroupMidScratch s0 ∗ Frame)
        hUse h21 h22 hsc h23 hw hi (by omega) hbrkStart hpc hrun hal hcl hf hcost hcount hsum
        hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupPrepPl26.base + 820#64) hcl
  refine SepWP.seq hPrefix ?_
  rintro s Q hpcs hruns ⟨prepared, sm, ivsf, Qmeta, hp, hm, hc, hcons, hcov, hmap, _⟩
  apply SepWP.done hpcs hruns
  intro hcls
  have hstate := tierCAllocatorGroupCountedPost_state hp hm hc
  have hJoin := tierCAllocatorVm_group_counted_mid h n sInit sOrig s0 prepared sm s inflight γ brkStart b
    ivs ivsf st errno sc req Qmeta Frame Q hi.2.2.1 hp hm hc hinflight hSmall hge14 hsc hReq hAct0
    hsp h19 h20 h27 h28 hbrkStart h25 hpcs hruns
    (by simpa only [State.spAligned, hstate.1] using hal) hcls hf hcost hcount hcons hcov hmap
  exact SepWP.of_sameHooks
    (P := tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
    (Q := tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none))
    (by intro pc; simp only [tierCGroupPrepPC26, tierCGroupRoutePC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hcls 26 (by decide)).of_base_code rfl rfl) hJoin

end CaseStudies.AlloyRlp.Proofs
