module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeUnlockEnv
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeKeptEnv
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorPostEnvResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCFreeFull
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Both outcomes of the real nontrivial_free caller, from the original
unlock join through full RET. Current roots, global physical conservation,
RW/mapped covers and no-orphan mappings follow the returned retirement
certificate and the actual optional munmap; no model-success premise. -/
theorem free_full_tail [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (staticIvs : List (BitVec 64 × Nat)) (st st' : MallocngSt)
    (initial : Memory) (s0 s : State) (w5 : BitVec 64)
    (hpc : s.pc = tierCFreePl24.base + 708#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (h21 : s.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock)
    (hcs : CalleeSaved22_28 s0 s)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hcov : HeapRwCover initial s.mem (dynamicRootRegions st))
    (hmap : ∀ a, (s.mem.perm a).mapped = true →
      MallocngInIntervals (staticIvs ++ dynamicRootRegions st) a) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf (dynamicRootRegions st') s ∗
        NfRetSep st st' (s.readReg64 .x0) (s.readReg64 .x1) ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧
        physPlusRw sf = physPlusRw s ∧ s.physMemAvail ≤ sf.physMemAvail ∧
        MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st') s.mem sf.mem ∧
        HeapRwCover initial sf.mem (dynamicRootRegions st') ∧
        (∀ a, (sf.mem.perm a).mapped = true →
          MallocngInIntervals (staticIvs ++ dynamicRootRegions st') a) ∧
        (Q ⊢ stackFrame s0 272 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf (dynamicRootRegions st') sf)) := by
  unfold NfRetSep
  by_cases hz : s.readReg64 .x1 = 0#64
  · simp only [hz, ↓reduceIte]
    wp_focus_pure; intro hDyn
    refine SepWP.mono (free_kept_tail_env γ tp brkStart bf (dynamicRootRegions st') s0 s w5
      hpc hrun hsp hal hal0 hz h21 hcs hcl) ?_
    rintro sf Q _ _ ⟨hspf, hcsf, hphysf, hmemf, hbrkf, hprocf, hQ⟩
    have hp : sf.mem.perm = s.mem.perm := congrArg Memory.perm hmemf
    have hn : MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st') s.mem sf.mem := by
      rw [hDyn]
      exact noOrphanMappings_refl_of_perm_eq hp
    refine ⟨hspf, hcsf, hprocf, hbrkf, ?_, by omega, hn,
      heapRwCover_noOrphan_perm initial s.mem sf.mem _ _ hp hcov hn,
      heapMappedCover_noOrphan_perm s.mem sf.mem staticIvs _ _ hp hmap hn, hQ⟩
    unfold physPlusRw
    rw [hphysf, hmemf]
  · simp only [hz, ↓reduceIte]
    wp_focus_pure; rintro ⟨hpos, haddr, hlen, hfit, hret⟩
    let addr := s.readReg64 .x0
    let len := s.readReg64 .x1
    have hUnlock := free_unlock_env γ tp brkStart bf (dynamicRootRegions st') s addr len
      hpc hrun hal rfl rfl h21 hcl
    refine SepWP.weaken_pre (by sep_entail)
      (SepWP.seq (heapVecU8_frame hUnlock
        (F := memRegion addr len.toNat ∗ memMapped addr len.toNat ∗
          stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)) ?_)
    rintro su Qu hpcu hrunu ⟨Qe, hu, hQu⟩
    rcases hu with ⟨hspu, hcsu, hprocu, hbrku, hmemu, hphysu, h19u, h20u, hQe⟩
    apply SepWP.weaken_pre (Entails.trans hQu (sepConj_mono_left hQe))
    have hclu : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl su.mem := by rw [hmemu]; exact hcl
    have hcsu22 : CalleeSaved22_28 s0 su := calleeSaved22_28_trans hcs
      (by simpa only [CalleeSaved22_28, arm64_norm] using free_calleeSaved22_of_preserved hcsu)
    refine SepWP.mono (free_retired_finish_env γ tp brkStart bf (dynamicRootRegions st')
      s0 su w5 addr len hz haddr hlen hfit hpcu hrunu (hspu.trans hsp)
      (by simpa only [State.spAligned, hspu] using hal) hal0 h19u h20u hcsu22 hclu) ?_
    rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hbrkf, hpermf, hphysf, hfree, hcon, hQ⟩
    have hp : sf.mem.perm = (s.mem.unmapNonFrozen addr len.toNat).perm := by rwa [hmemu] at hpermf
    have hcv := retired_current_resources staticIvs (dynamicRootRegions st) (dynamicRootRegions st')
      hp hfree hret hcov hmap
    refine ⟨hspf, hcsf, MallocngProcPreserved.trans hprocu hprocf,
      hbrkf.trans hbrku, ?_, ?_, hcv.1, hcv.2.1, hcv.2.2, hQ⟩
    · rw [hcon]
      unfold physPlusRw
      rw [hphysu, hmemu]
    · rw [hphysf, hphysu]; omega

end CaseStudies.AlloyRlp.Proofs.TierCFree
