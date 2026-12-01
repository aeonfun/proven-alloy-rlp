module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeFullTail

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open CaseStudies.AlloyRlp.Proofs.TierCFreeFull
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete original slow libc_free: actual setup/BL, all recursive
nontrivial_free branches, unlock, optional munmap/errno restoration and RET.
Exact current heap roots index both returned environment and global covers. -/
theorem free_slow_full [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs staticIvs : List (BitVec 64 × Nat)) (initial : Memory)
    (st : MallocngSt) (g : GroupDesc) (idx : Nat)
    (s0 s : State) (w5 : BitVec 64)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hidx31 : idx ≤ 31) (hCnt : MallocngCountIvsWF bf ivs st)
    (hpc : s.pc = tierCFreePl24.base + 0x2a0#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (htp : s.tpidrEl0 = tp) (hbrks : s.brkStart = brkStart)
    (h19 : s.readReg64 .x19 = g.metaPtr)
    (h20 : s.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64)
    (hcs : CalleeSaved22_28 s0 s)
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
  let Core := MallocngRoTablesA tierCEnframeStoreAddrs ∗
    MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bf.liveCost bf.peakCost st
  let Saved := stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5
  refine SepWP.weaken_pre (P' := MallocngRuntime tierCEnframeStoreAddrs tp ∗ (Core ∗ Saved))
    (by dsimp only [Core, Saved]; sep_entail) ?_
  refine SepWP.seq (heapVecU8_frame (free_slow_call_enter s tp g.metaPtr idx hidx31 hpc hrun h19 h20)
    (F := Core ∗ Saved)) ?_
  rintro sm Qm hpcm hrunm ⟨Qe, he, hQm⟩
  rcases he with ⟨⟨hspm, hmemm, hphysm, hbrkm, hprocm, hcsm, h0m, h1m, hlrm⟩, hQe⟩
  apply SepWP.weaken_pre (Entails.trans hQm (sepConj_mono_left hQe))
  have hclm : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sm.mem := by rw [hmemm]; exact hcl
  have halm : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hal
  have hNf := nontrivial_full_resources γ tp brkStart bf ivs st g idx sm hg hi hs hCnt
    hpcm hrunm halm (hprocm.2.2.1.trans htp) (hprocm.2.2.2.1.trans hbrks) h0m h1m
  have hCall := SepWP.of_sameHooks
    (P := tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
    (Q := tierCNfPC23.rebase tierCNfPl23.base (fun _ => none))
    (by intro pc; simp only [tierCFreePC24, tierCNfPC23, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 23 (by decide)).of_base_code rfl rfl) hNf
  rw [hlrm] at hCall
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCFreePl24.base + 708#64) hclm
  refine SepWP.weaken_pre ?_ (SepWP.seq (heapVecU8_frame hCall (F := LibcFreeSpillSlots s0.sp s0 w5)) ?_)
  · dsimp only [Core, Saved]
    rw [stackFrame, hspm, hsp]
    rw [← stackFrameAt_eq_memRegion (s0.sp - 48#64) 224, hbrkm]
    sep_entail
  · rintro sn Qn hpcn hrunn ⟨Qb, hn, hQn⟩
    rcases hn with ⟨hpresn, hspn, hcsn, hQb⟩
    apply SepWP.done hpcn hrunn
    intro hcln
    apply SepWP.weaken_pre (Entails.trans hQn (sepConj_mono_left hQb))
    simp only [sepExists_sepConj_left]
    apply SepWP.exists_elim; intro st'
    wp_focus_pure; intro hprocn
    have h21n : sn.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock := by
      rw [hcsn.2.2.1, hcsm.2.2.1]
      simp [arm64_norm]
    have hcsn22 : CalleeSaved22_28 s0 sn := calleeSaved22_28_trans hcs
      (by simpa only [CalleeSaved22_28, arm64_norm] using
        (calleeSaved22_28_trans (free_calleeSaved22_of_preserved hcsm)
          (free_calleeSaved22_of_preserved hcsn)))
    have hp : sn.mem.perm = s.mem.perm := hpresn.2.1.trans (congrArg Memory.perm hmemm)
    have hcovn : HeapRwCover initial sn.mem (dynamicRootRegions st) := by
      rw [← hCnt.2.2.1]
      intro a ha
      exact hcov a (by rwa [← hp])
    have hmapn : ∀ a, (sn.mem.perm a).mapped = true →
        MallocngInIntervals (staticIvs ++ dynamicRootRegions st) a := by
      rw [← hCnt.2.2.1]
      intro a ha; exact hmap a (by rwa [← hp])
    have hTail := free_full_tail γ tp brkStart bf staticIvs st st' initial s0 sn w5
      hpcn hrunn (hspn.trans (hspm.trans hsp))
      (by simpa only [State.spAligned, hspn, hspm] using hal) hal0 h21n hcsn22 hcln hcovn hmapn
    refine SepWP.weaken_pre ?_ (SepWP.mono hTail ?_)
    · sep_entail
    · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hbrkf, hcon, hphysf, hNo, hcv, hmp, hQ⟩
      have hphysn : sn.physMemAvail = s.physMemAvail := hpresn.2.2.2.2.1.trans hphysm
      refine ⟨hspf, hcsf, MallocngProcPreserved.trans hprocm
        (MallocngProcPreserved.trans hprocn hprocf),
        hbrkf.trans (hpresn.2.2.1.trans hbrkm), ?_, by omega,
        dynamicRootRegions st', ?_, hcv, hmp, hQ⟩
      · rw [hcon]
        unfold physPlusRw
        rw [hphysn, rwBytes_congr (congrFun hp)]
      · intro a ha hb
        apply hNo a ha
        rcases hb with hb | hb
        · exact Or.inl (by rwa [hp])
        · exact Or.inr (hCnt.2.2.1 ▸ hb)

end CaseStudies.AlloyRlp.Proofs.TierCFree
