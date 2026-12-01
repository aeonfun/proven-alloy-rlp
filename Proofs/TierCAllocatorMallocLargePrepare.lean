module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeSeqCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual large-malloc mapping and sequence preparation through the metadata
BL. The real pending user mapping remains outside the concrete roots, with
its byte/mapping ownership and exact physical debit. Reviewed resources fund
the mapping and leave the complete metadata reserve. -/
theorem tierCAllocatorVm_malloc_large_prepare [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat) (errno : BitVec 32)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx20 : (s0.readReg64 .x20).toNat = req)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let len := pageAlignUp (req + 20)
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (tierCLargePl27.base + 576#64) s0
      (stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => ∃ mb : BitVec 64,
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        MallocImplUntouchedCS s0 sf ∧ sf.readReg64 .x19 = mb ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧
        sf.readReg64 .x24 = pageOf (nestedMpl.ρ "__malloc_lock") ∧
        sf.readReg64 .x25 = pageOf (nestedMpl.ρ "__malloc_context") ∧
        mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
        (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len) ∧
        MallocngMappedDelta 1 len s0.mem sf.mem ∧
        sf.mem.perm = (s0.mem.mapZero mb len).perm ∧ sf.physMemAvail = s0.physMemAvail - len ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
        (Q ⊢ stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          MallocngCoreStInflightA inflight γ A brkStart sf.brk b.liveCost b.peakCost
            (tierCAllocatorAfterSeq st) ∗
          ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let len := pageAlignUp (req + 20)
  have hs : stackFrame s0 144 = stackFrame s0 64 ∗ memRegion (s0.sp - 144#64) 80 := by
    unfold stackFrame
    rw [memRegion_split (s0.sp - 144#64) 80 64 (by decide)]
    rw [show s0.sp - 144#64 + 80#64 = s0.sp - 64#64 by bv_arith]
    exact sepConj_comm _ _
  have hmap := tierCAllocatorVm_malloc_large_core h n sInit s0 inflight γ brkStart b ivs st
    req errno hreq hx20 hi hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCLargePl27.base + 512#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hmap
    (F := memRegion (s0.sp - 144#64) 80 ∗ ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ?_)
  · rw [hs]; sep_entail
  · intro sm Q hpcm hrunm hp
    apply SepWP.done hpcm hrunm
    intro hclm
    rcases hp with ⟨mb, hspm, hcsm, hprocm, hbrkm, h0, hne, hneg, hal, hfit,
      hdisj, hdelta, hperm, hphys, hcons, hup, hreserve, hleft, he⟩
    apply SepWP.weaken_pre (sepConj_mono_left he)
    have h20 : sm.readReg64 .x20 = BitVec.ofNat 64 req := by
      have he20 : s0.readReg64 .x20 = BitVec.ofNat 64 req := by
        rw [← hx20]
        simp
      simpa only [arm64_norm] using hcsm.readReg64_x20.trans he20
    have hwm : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk
        b.liveCost b.peakCost st := hbrkm ▸ hw
    have hseq := tierCAllocatorVm_malloc_large_seq_core sm inflight γ brkStart b st mb req
      hwm hneg hpcm hrunm h0 h20
    have hseq' := SepWP.of_sameHooks
      (P := tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (Q := tierCLargeSeqPC27.rebase tierCLargeSeqPl27.base (fun _ => none))
      (by intro pc; simp only [tierCLargePC27, tierCLargeSeqPC27,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclm 27 (by decide)).of_base_code rfl rfl) hseq
    refine SepWP.weaken_pre (by sep_entail) (heapVecU8_seq_frame hseq'
      (F := stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
        memRegion (s0.sp - 144#64) 80 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ?_)
    intro sf Qf hpcf hrunf ⟨hspf, hbrkf, hpermf, hphysf, hprocf, hcsf, h19, h20f, h24, h25, hef⟩
    apply SepWP.done hpcf hrunf
    have hcs0 : MallocImplUntouchedCS s0 sm :=
      ⟨by simpa only [arm64_norm] using hcsm.readReg64_x26,
       by simpa only [arm64_norm] using hcsm.readReg64_x27,
       by simpa only [arm64_norm] using hcsm.readReg64_x28,
       by simpa only [arm64_norm, calleeSavedVRegs] using hcsm.vregs⟩
    refine ⟨mb, hspf.trans hspm, procPres_trans hprocm hprocf, hbrkf.trans hbrkm,
      ⟨hcsf.1.trans hcs0.1, hcsf.2.1.trans hcs0.2.1, hcsf.2.2.1.trans hcs0.2.2.1,
        hcsf.2.2.2.trans hcs0.2.2.2⟩, h19, h20f, h24, h25, hne, hneg, hal, hfit, hdisj,
      mappedDelta_congr_perm_right hdelta hpermf, hpermf.trans hperm,
      hphysf.trans hphys, ?_, ?_, by omega, by omega, ?_⟩
    · unfold physPlusRw at hcons ⊢
      rw [hphysf, rwBytes_congr (congrFun hpermf)]
      exact hcons
    · intro a hm hrw
      exact hup a hm (by rw [← hpermf]; exact hrw)
    · apply Entails.trans (sepConj_mono_left hef)
      rw [hs]
      dsimp only [A, len]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
