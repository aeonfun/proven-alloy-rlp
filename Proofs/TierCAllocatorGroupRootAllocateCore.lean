module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootPrepare
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootMapCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Concrete owned root branch from +860 through every sequence/bounce/count/size
case, real mmap BL, standard syscall/errno wrapper and full RET at +1112.
The original reviewed allowance funds the actual selected mapping. Current
concrete roots/live/count state and pending metadata stay framed throughout;
the returned mapping is real owned pending memory, before group absorption. -/
theorem tierCAllocatorVm_group_root_allocate_core [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s : State)
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hReserved : st.reservedMetas ≠ [])
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hgt : 2048 < cnt * slotStride sc + 16) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hCnt : cnt = Cost.cntSel sc (s.readReg64 .x2).toNat)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64) (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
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
      (tierCGroupBouncePl26.base + 1112#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
       stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F)
      (fun sf Q => ∃ unmap bounces seq cntf len mb,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        RootMmapParamsOk sc cntf len ∧ (cntf = 1 → req + 20 ≤ len) ∧
        len ≤ Cost.rootBytesAt sc (s.readReg64 .x2).toNat ∧
        AllocSlotStPres sc st st1 ∧ MallocngCountIvsWF b ivs st1 ∧
        sf.sp = s.sp ∧ MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧
        sf.readReg64 .x0 = mb ∧ sf.readReg64 .x19 = s.readReg64 .x19 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cntf ∧
        sf.readReg64 .x21 = s.readReg64 .x21 ∧ sf.readReg64 .x22 = s.readReg64 .x22 ∧
        sf.readReg64 .x23 = s.readReg64 .x23 ∧ sf.readReg64 .x24 = s.readReg64 .x24 ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        calleeSavedVRegs sf = calleeSavedVRegs s ∧
        mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + pageAlignUp len ≤ 2^48 ∧
        (∀ r ∈ dynamicRootRegions st1, DisjointRegions r.1 r.2 mb (pageAlignUp len)) ∧
        MallocngMappedDelta 1 (pageAlignUp len) s.mem sf.mem ∧
        sf.mem.perm = (s.mem.mapZero mb (pageAlignUp len)).perm ∧
        sf.physMemAvail = s.physMemAvail - pageAlignUp len ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwUpgrade s.mem sf.mem ivs ∧
        8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost st1 ∗
          (mb ↦ₛ List.replicate (pageAlignUp len) 0#8) ∗ memMapped mb (pageAlignUp len) ∗
          stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F))
      (fun _ => ⌜False⌝) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupBouncePl26.base + 1084#64) hcl
  refine SepWP.seq (tierCAllocatorVm_group_root_prepare inflight sc req cnt γ brkStart b ivs st s
    (stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F)
    hwf hi hReserved hsc hReq hlo hhi hgt hprod h25 hCnt hpc hrun hx0 hx4 hx6 hx20 hx21 hx22 hx24 hx25 hx27) ?_
  rintro sm Qm hpcm hrunm ⟨unmap, bounces, seq, cntf, len, hOk, hRq, hLen, hUnm, hBnc, hBound,
    hspm, halm, hpspm, hpermm, hphysm, hPres, hi1, h20m, h26m, hrm, hQm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hconsm : physPlusRw sm = physPlusRw sInit := by
    unfold physPlusRw at hconserve ⊢
    rw [hphysm, rwBytes_congr (congrFun hpermm)]; exact hconserve
  have hcoverm : HeapRwCover sInit.mem sm.mem ivs := by
    intro a ha; exact hcover a (by rw [← hpermm]; exact ha)
  have hmapm : ∀ a, (sm.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
    intro a ha; exact hmapped a (by rw [← hpermm]; exact ha)
  have h26nat : (sm.readReg64 .x26).toNat = len := by
    rw [h26m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hOk.2.2.2.2.1; omega)]
  have hMap := tierCAllocatorVm_group_root_map_core h n sInit sm inflight γ brkStart b ivs
    (tierCGroupBookkeepingSt st unmap bounces seq) len errno
    (by have := hOk.2.2.1; omega) hOk.2.2.2.2.1 h26nat hi1 hpcm hrunm
    (halm.trans hal) hclm hf hcost hcount hsum hconsm hcoverm hmapm
  have hReorder : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost
      (tierCGroupBookkeepingSt st unmap bounces seq) ∗ stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F) =
      ((stackFrame sm 64 ∗ ((sm.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost
          (tierCGroupBookkeepingSt st unmap bounces seq)) ∗ F) := by
    simp only [stackFrame, hspm, hpspm.1.2.2.1]; ac_rfl
  apply SepWP.weaken_pre (Entails.trans hQm (Entails.of_eq hReorder))
  refine heapVecU8_seq_frame hMap ?_
  rintro sf Qf hpcf hrunf ⟨mb, hspf, hcsf, hprocf, hbrkf, h0f, hne, hneneg, hdiv, hfit, hdisj,
    hdelta, hperm, hphys, hconservef, hu, h8192, hreserve, hQf⟩
  apply SepWP.done hpcf hrunf
  have hbrkm : sm.brk = s.brk := hpspm.2.1
  have hperms : sf.mem.perm = (s.mem.mapZero mb (pageAlignUp len)).perm := by
    rw [hperm]
    funext a
    simp only [Memory.perm_mapZero]
    rw [hpermm]
  have hd : MallocngMappedDelta 1 (pageAlignUp len) s.mem sf.mem :=
    mappedDelta_perm_left hpermm hdelta
  have hup : HeapRwUpgrade s.mem sf.mem ivs := by
    simpa only [HeapRwUpgrade, hpermm] using hu
  refine ⟨unmap, bounces, seq, cntf, len, mb, hOk, hRq, hLen, hPres, hi1,
    hspf.trans hspm, MallocngProcPreserved.trans hpspm.1 hprocf, hbrkf.trans hbrkm, h0f, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hcsf.2.2.2.2.2.2.2.2.2.2.2.trans hpspm.2.2, hne, hneneg, hdiv, hfit, hdisj,
    hd, hperms, hphys.trans (congrArg (fun q => q - pageAlignUp len) hphysm),
    hconservef, hup, h8192, hreserve, ?_⟩
  · exact hcsf.1.trans (hrm .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hcsf.2.1.trans h20m
  · exact hcsf.2.2.1.trans (hrm .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hcsf.2.2.2.1.trans (hrm .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hcsf.2.2.2.2.1.trans (hrm .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hcsf.2.2.2.2.2.1.trans (hrm .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact hcsf.2.2.2.2.2.2.2.1.trans h26m
  · apply Entails.trans (sepConj_mono_left hQf)
    simp only [stackFrame, hspm, hpspm.1.2.2.1, hbrkf]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
