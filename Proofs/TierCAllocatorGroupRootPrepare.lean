module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Complete actual root bookkeeping and every mapping count/size decision.
The real concrete successor and exact current footprint survive. Selected
mapping length refines the mathematical class/usage bound, including exact
single-slot request fit. No allocation-success or allocator premise. -/
theorem tierCAllocatorVm_group_root_prepare [RlpTierCHeapPlaced]
    (inflight sc req cnt : Nat) (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hReserved : st.reservedMetas ≠ [])
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hgt : 2048 < cnt * slotStride sc + 16) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hCnt : cnt = Cost.cntSel sc (s.readReg64 .x2).toNat)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64) (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none))
      (tierCGroupBouncePl26.base + 1084#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗ F)
      (fun sf Q => ∃ unmap bounces seq cntf len,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        RootMmapParamsOk sc cntf len ∧ (cntf = 1 → req + 20 ≤ len) ∧
        len ≤ Cost.rootBytesAt sc (s.readReg64 .x2).toNat ∧
        unmap.length = 32 ∧ bounces.length = 32 ∧ (∀ b ∈ bounces, b.toNat ≤ 150) ∧
        sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧ MallocngCountIvsWF b ivs st1 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cntf ∧ sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
          r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 → sf.readReg64 r = s.readReg64 r) ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost st1 ∗ F)) := by
  refine SepWP.seq (tierCAllocatorVm_group_root_core inflight sc γ brkStart b.liveCost b.peakCost st s F
    hwf hReserved hsc hpc hrun hx22 hx21) ?_
  rintro sm Qm hpcm hrunm ⟨unmap, bounces, seq, hUnmap, hBnc, hBound, hspm, halm, hpspm,
    hpermm, hphysm, hPres, hrm, h39m, h31m, hQm⟩
  apply SepWP.weaken_pre hQm
  have hkeep : ∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
      sm.readReg64 r = s.readReg64 r := hrm
  change sm.pc = tierCGroupSizePl26.base + 1024#64 at hpcm
  refine SepWP.mono (tierCAllocatorVm_group_root_size_select sm sc req cnt _ hsc hReq hlo hhi hgt hprod h25
    hpcm hrunm
    ((hkeep .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx0)
    ((hkeep .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx4)
    ((hkeep .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx6)
    (fun h => (h39m h).2)
    ((hkeep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx20)
    ((hkeep .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21)
    ((hkeep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx24)
    ((hkeep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25)
    ((hkeep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx27)) ?_
  rintro sf Qf _ _ ⟨cntf, len, hOk, hRq, ⟨c, hRel, hLen⟩, _, hspf, half, hns, h20f, h26f, hrf, rfl⟩
  have hLenBound := Cost.rootLen_le_rootBytesAt' hsc hCnt hgt hRel
    (fun hs => ⟨congrArg BitVec.toNat (h31m (by omega)), (h39m hs).1⟩) hLen
  refine ⟨unmap, bounces, seq, cntf, len, hOk, hRq, hLenBound,
    hUnmap, hBnc, hBound, hspf.trans hspm, half.trans halm, hpspm.trans hns.pure,
    (congrArg Memory.perm hns.mem).trans hpermm, hns.phys.trans hphysm,
    hPres, tierCGroupBookkeepingSt_countIvs hi unmap bounces seq, h20f, h26f,
    fun r r0 r1 r2 r3 r5 r7 r8 r9 r20 r25 r26 r27 =>
      (hrf r r0 r1 r3 r20 r25 r26 r27).trans (hkeep r r1 r2 r3 r5 r7 r8 r9), ?_⟩
  rw [hns.pure.2.1]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
