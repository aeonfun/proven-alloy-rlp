module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootPrepare

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual root branch from +860 through every sequence/bounce/count/size
case, real mmap BL, standard syscall/errno wrapper and full RET at +1112.
The original reviewed allowance funds the actual selected mapping. Current
concrete roots/live/count state and pending metadata stay framed throughout;
the returned mapping is real owned pending memory, before group absorption. -/
theorem tierCAllocatorVm_group_root_allocate [RlpTierCHeapPlaced]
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
      (fun sf Q => ∃ (prepared : State), ∃ unmap bounces seq cntf len,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        RootMmapParamsOk sc cntf len ∧ (cntf = 1 → req + 20 ≤ len) ∧
        len ≤ Cost.rootBytesAt sc (s.readReg64 .x2).toNat ∧
        prepared.sp = s.sp ∧ PureStatePres s prepared ∧
        prepared.mem.perm = s.mem.perm ∧ prepared.physMemAvail = s.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧ MallocngCountIvsWF b ivs st1 ∧
        physPlusRw prepared = physPlusRw sInit ∧
        HeapRwCover sInit.mem prepared.mem ivs ∧
        (∀ a, (prepared.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) ∧
        prepared.readReg64 .x20 = BitVec.ofNat 64 cntf ∧ prepared.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
          r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 → prepared.readReg64 r = s.readReg64 r) ∧
        sf.sp = s.sp ∧ CalleeSavedPreserved prepared sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s.tpidrEl0 errno len).post () prepared sf ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart prepared.brk b.liveCost b.peakCost st1 ∗ F)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupBouncePl26.base + 1084#64) hcl
  refine SepWP.seq (tierCAllocatorVm_group_root_prepare inflight sc req cnt γ brkStart b ivs st s
    (stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F)
    hwf hi hReserved hsc hReq hlo hhi hgt hprod h25 hCnt hpc hrun hx0 hx4 hx6 hx20 hx21 hx22 hx24 hx25 hx27) ?_
  rintro sm Qm hpcm hrunm ⟨unmap, bounces, seq, cntf, len, hOk, hRq, hLen, _hUnm, _hBnc, _hBound,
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
  have hMap := tierCAllocatorVm_group_root_map_resources h n sInit sm b ivs len errno
    (by have := hOk.2.2.1; omega) hOk.2.2.2.2.1 h26nat hpcm hrunm
    (halm.trans hal) hclm hf hcost hcount hi.2.2.2.1 hsum hconsm hcoverm hmapm
  have hReorder : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost
      (tierCGroupBookkeepingSt st unmap bounces seq) ∗ stackFrame s 64 ∗ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ F) =
      ((stackFrame sm 64 ∗ ((sm.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ∗
        (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sm.brk b.liveCost b.peakCost
          (tierCGroupBookkeepingSt st unmap bounces seq) ∗ F)) := by
    simp only [stackFrame, hspm, hpspm.1.2.2.1]; ac_rfl
  apply SepWP.weaken_pre (Entails.trans hQm (Entails.of_eq hReorder))
  refine heapVecU8_seq_frame hMap ?_
  rintro sf Qf hpcf hrunf ⟨hspf, hcsf, hQf⟩
  apply SepWP.done hpcf hrunf
  refine ⟨sm, unmap, bounces, seq, cntf, len, hOk, hRq, hLen, hspm, hpspm, hpermm, hphysm,
    hPres, hi1, hconsm, hcoverm, hmapm, h20m, h26m, hrm, hspf.trans hspm, hcsf, ?_⟩
  simpa only [hpspm.1.2.2.1] using sepConj_mono_left hQf

end CaseStudies.AlloyRlp.Proofs
