module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootResources
public import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Real root-group mapping over the entire current concrete allocator heap. Actual
returned byte/mapping ownership proves freshness from every current root;
the old concrete core and all ghost/caller resources survive. The unchanged
reviewed allowance funds the raw mapping and leaves the reviewed remaining step reserve.
No allocator or independent success/disjointness premise. -/
theorem tierCAllocatorVm_group_root_map_core [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (rawlen : Nat) (errno : BitVec 32)
    (hpos : 0 < rawlen) (hmax : rawlen ≤ 1048576) (hx26 : (s0.readReg64 .x26).toNat = rawlen)
    (hi : MallocngCountIvsWF b ivs st)
    (hpc : s0.pc = tierCGroupMapPl26.base + 1084#64) (hrun : s0.status = .Running)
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
    let len := pageAlignUp rawlen
    SepWP (tierCGroupMapPC26.rebase tierCGroupMapPl26.base (fun _ => none))
      (tierCGroupMapPl26.base + 1112#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st)
      (fun sf Q => ∃ mb : BitVec 64,
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.readReg64 .x0 = mb ∧
        mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
        (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len) ∧
        MallocngMappedDelta 1 len s0.mem sf.mem ∧
        sf.mem.perm = (s0.mem.mapZero mb len).perm ∧ sf.physMemAvail = s0.physMemAvail - len ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        8192 ≤ sf.physMemAvail ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail - 8192 ∧
        (Q ⊢ stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          MallocngCoreStInflightA inflight γ A brkStart sf.brk b.liveCost b.peakCost st ∗
          (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let len := pageAlignUp rawlen
  have hcall := tierCAllocatorVm_group_root_map_resources h n sInit s0 b ivs rawlen errno
    hpos hmax hx26 hpc hrun hsp hcl hf hcost hcount hi.2.2.2.1 hsum hconserve hcover hmapped
  have hfCall := heapVecU8_frame hcall
    (F := MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st)
  refine SepWP.weaken_pre (by dsimp only [A]; sep_entail) (SepWP.seq hfCall ?_)
  intro sf Q hpcf hrunf ⟨Qr, ⟨hspf, hcsf, he⟩, heframe⟩
  apply SepWP.weaken_pre heframe
  apply SepWP.weaken_pre (sepConj_mono_left he)
  simp only [tierCAllocatorVmMmapRwSpec, sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim
  intro mb
  apply SepWP.pure_elim
  rintro ⟨hproc, hbrkf, h0, hne, hneneg, hal, hfit, hdelta, hperm, hphys, hc⟩
  apply SepWP.with_sat
  rintro ⟨R, hm⟩
  have hmD : sf.mem ⊨ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
      MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ R) :=
    Satisfies.of_entails hm (by dsimp only [len]; sep_entail)
  have hpos : 4096 ≤ len := by dsimp only [len]; unfold pageAlignUp PAGE_SIZE; omega
  have hdisj := fresh_mmap_disjoint_A hmD (Nat.mod_eq_zero_of_dvd hal)
    (Nat.mod_eq_zero_of_dvd (pageAlignUp_dvd _)) hpos hfit
  have hcf : physPlusRw sf = physPlusRw sInit := hc.trans hconserve
  have hu := tierCAllocatorVm_mmapRw_upgrade hperm ivs
  have hr := tierCAllocatorMeta_pending_physical h n sInit s0 sf b ivs 1 len hf hcost hsum
    hcover hu hdelta hcf (tierCAllocatorGroupRoot_map_bound h n rawlen hmax)
  apply SepWP.done hpcf hrunf
  refine ⟨mb, hspf, hcsf, hproc, hbrkf, h0, hne, hneneg, hal, hfit, hdisj, hdelta,
    hperm, hphys, hcf, hu, hr.1, hr.2.1, ?_⟩
  rw [hbrkf]
  dsimp only [len, A]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
