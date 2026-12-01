module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeFullDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete actual stock free of an owned block. The live slot, every
dispatch case and every recursive retirement are derived and executed from
heap ownership. Returned roots index the same environment, no-orphan
transition and global resource covers. No allocator premise is used. -/
theorem free_owned_full [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs staticIvs : List (BitVec 64 × Nat)) (initial : Memory)
    (s0 : State) (p : BitVec 64) (bs : List (BitVec 8))
    (hpc : s0.pc = tierCFreePl24.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true) (h0 : s0.readReg64 .x0 = p)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcov : HeapRwCover initial s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ ivs) a) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        MallocngBlockToken γ p bs.length ∗ (p ↦ₛ bs) ∗ stackFrame s0 272)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧ s0.physMemAvail ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat),
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
          HeapRwCover initial sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) ∧
          (Q ⊢ stackFrame s0 272 ∗ MallocngEnv mallocngIface γ tierCEnframeStoreAddrs
            tp brkStart (mallocngFreeBudget false bs.length bgt) roots sf)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCFreePl24.base + 0x228#64) hcl
  refine SepWP.seq (free_owned_release γ tp brkStart bgt ivs s0 p bs hpc hrun hal h0 hcl) ?_
  rintro sr Qr hpcr hrunr ⟨hphysr, hpermr, hbrkr, hprocr, hspr, halr, hcsr,
    htp, hbrks, st, g, idx, w5, hg, ⟨hi, hs⟩, hidx, hsc, hlast, hCnt,
    h5, h6, h7, h19, h20, hQr⟩
  apply SepWP.done hpcr hrunr
  intro hclr
  apply SepWP.weaken_pre hQr
  have hcvr : HeapRwCover initial sr.mem ivs := by
    intro a ha; exact hcov a (by rwa [← hpermr])
  have hmpr : ∀ a, (sr.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ ivs) a := by
    intro a ha; exact hmap a (by rwa [← hpermr])
  refine SepWP.mono (free_release_finish γ tp brkStart (mallocngFreeBudget false bs.length bgt)
    ivs staticIvs initial st g idx s0 sr w5 hg hi hs hidx hsc hlast hCnt hpcr hrunr
    hspr halr hal (hprocr.2.2.1.trans htp) (hprocr.2.2.2.1.trans hbrks)
    hpermr hprocr hcsr h5 h6 h7 h19 h20 hclr hcvr hmpr) ?_
  rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hbrkf, hcon, hphysf, roots, hNo, hcv, hmp, hQ⟩
  refine ⟨hspf, hcsf, MallocngProcPreserved.trans hprocr hprocf,
    hbrkf.trans hbrkr, ?_, by omega, roots, ?_, hcv, hmp, hQ⟩
  · rw [hcon]
    unfold physPlusRw
    rw [hphysr, rwBytes_congr (congrFun hpermr)]
  · intro a ha hb
    apply hNo a ha
    rcases hb with hb | hb
    · exact Or.inl (by rwa [hpermr])
    · exact Or.inr hb

end CaseStudies.AlloyRlp.Proofs.TierCFree
