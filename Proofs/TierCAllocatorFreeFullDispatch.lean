module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeSlowFull

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every original fast/slow release-dispatch outcome through full RET.
No branch restriction is assumed; the real slow body handles queue insertion
and every root/nested retirement, retaining exact successor resources. -/
theorem free_release_finish [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs staticIvs : List (BitVec 64 × Nat)) (initial : Memory) (st : MallocngSt) (g : GroupDesc) (idx : Nat)
    (s0 s : State) (w5 : BitVec 64)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hidx31 : idx ≤ 31) (hSc : g.sc < 48 ∨ g.sc = 63) (hLast : g.sc = 63 → g.lastIdx = 0)
    (hCnt : MallocngCountIvsWF bf ivs st)
    (hpc : s.pc = tierCFreePl24.base + 0x228#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (htp : s.tpidrEl0 = tp) (hbrks : s.brkStart = brkStart)
    (hperm0 : s.mem.perm = s0.mem.perm) (hproc0 : MallocngProcPreserved s0 s)
    (hcs : CalleeSaved22_28 s0 s)
    (h5 : s.readReg32 .x5 = 1#32 <<< idx)
    (h6 : s.readReg32 .x6 = (2#32 <<< g.lastIdx) - 1#32)
    (h7 : s.readReg64 .x7 = tierCEnframeStoreAddrs.libc)
    (h19 : s.readReg64 .x19 = g.metaPtr)
    (h20 : s.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hcov : HeapRwCover initial s.mem ivs)
    (hmap : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ ivs) a) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bf.liveCost bf.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧
        physPlusRw sf = physPlusRw s ∧ s.physMemAvail ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat),
          MallocngNoOrphanMappings ivs roots s.mem sf.mem ∧
          HeapRwCover initial sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) ∧
          (Q ⊢ stackFrame s0 272 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf roots sf)) := by
  by_cases hFast : g.freedMask ≠ 0#32 ∧
      (g.availMask ||| g.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g.lastIdx) - 1#32
  · have hRun := free_fast_finish rfl γ tp brkStart s0.sp w5 bf ivs hg hi hs hidx31 hSc hLast
      hCnt hFast.1 hFast.2 s0 s hcl hpc hrun hsp rfl hal0 htp hbrks hperm0 hproc0 hcs h5 h6 h7 h19 h20
    refine SepWP.mono hRun ?_
    rintro sf Q _ _ ⟨hphysf, hpermf, hbrkf, hprocf, hspf, hcsf, hQ⟩
    have hNo : MallocngNoOrphanMappings ivs ivs s.mem sf.mem :=
      noOrphanMappings_refl_of_perm_eq hpermf
    refine ⟨hspf, hcsf, hprocf, hbrkf, ?_, by omega, ivs, hNo,
      heapRwCover_noOrphan_perm initial s.mem sf.mem ivs ivs hpermf hcov hNo,
      heapMappedCover_noOrphan_perm s.mem sf.mem staticIvs ivs ivs hpermf hmap hNo, hQ⟩
    unfold physPlusRw
    rw [hphysf, rwBytes_congr (congrFun hpermf)]
  · have hSlow : g.freedMask = 0#32 ∨
        (g.availMask ||| g.freedMask) + (1#32 <<< idx) = (2#32 <<< g.lastIdx) - 1#32 := by
      by_cases hFr : g.freedMask = 0#32
      · exact Or.inl hFr
      · right
        by_cases hAll : (g.availMask ||| g.freedMask) + (1#32 <<< idx) =
            (2#32 <<< g.lastIdx) - 1#32
        · exact hAll
        · exact False.elim (hFast ⟨hFr, hAll⟩)
    let Rest := MallocngRuntime tierCEnframeStoreAddrs tp ∗
      stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5
    have hDispatch := free_slow_dispatch γ brkStart bf st g idx s Rest hg hi hs hSlow
      hpc hrun h5 h6 h7 h19 h20
    refine SepWP.seq hDispatch ?_
    rintro sm Qm hpcm hrunm ⟨⟨hspm, hmemm, hphysm, hbrkm, hprocm, hcsm, h19m, h20m⟩, hQm⟩
    apply SepWP.weaken_pre hQm
    have hcs22 : CalleeSaved22_28 s0 sm := calleeSaved22_28_trans hcs
      (free_calleeSaved22_of_preserved hcsm)
    have hSlowRun := free_slow_full γ tp brkStart bf ivs staticIvs initial st g idx s0 sm w5
      hg hi hs hidx31 hCnt hpcm hrunm (hspm.trans hsp)
      (by simpa only [State.spAligned, hspm] using hal) hal0
      (hprocm.2.2.1.trans htp) (hprocm.2.2.2.1.trans hbrks) h19m h20m hcs22
      (by rw [hmemm]; exact hcl) (by rwa [hmemm]) (by rwa [hmemm])
    refine SepWP.weaken_pre ?_ (SepWP.mono hSlowRun ?_)
    · dsimp only [Rest]
      rw [hbrkm]
      exact Entails.refl _
    · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hbrkf, hcon, hphysf, roots, hNo, hcv, hmp, hQ⟩
      refine ⟨hspf, hcsf, MallocngProcPreserved.trans hprocm hprocf,
        hbrkf.trans hbrkm, ?_, by omega, roots, ?_, hcv, hmp, hQ⟩
      · rw [hcon]
        unfold physPlusRw
        rw [hphysm, hmemm]
      · rwa [hmemm] at hNo

end CaseStudies.AlloyRlp.Proofs.TierCFree
