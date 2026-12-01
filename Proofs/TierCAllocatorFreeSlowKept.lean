module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeKeptEnv

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original slow libc_free setup, complete already-queued nontrivial_free
body, real unlock and full caller return. Current roots, physical capacity,
all caller scratch and ABI are retained without an allocator premise. -/
theorem free_slow_kept [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (g : GroupDesc) (idx : Nat)
    (s0 s : State) (w5 : BitVec 64)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hidx31 : idx ≤ 31) (hCnt : MallocngCountIvsWF bf ivs st)
    (hMask : g.freedMask ||| g.availMask ≠ 0#32)
    (hNotAll : (g.availMask ||| g.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hpc : s.pc = tierCFreePl24.base + 0x2a0#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (htp : s.tpidrEl0 = tp) (hbrks : s.brkStart = brkStart)
    (h19 : s.readReg64 .x19 = g.metaPtr)
    (h20 : s.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64)
    (hcs : CalleeSaved22_28 s0 s)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bf.liveCost bf.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem.perm = s.mem.perm ∧
        sf.brk = s.brk ∧ MallocngProcPreserved s sf ∧
        (Q ⊢ stackFrame s0 272 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs sf)) := by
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
  have hNf := nontrivial_kept γ tp brkStart bf ivs st g idx sm hg hi hs hCnt hMask hNotAll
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
    rcases hn with ⟨hspn, hcsn, hphysn, hpermn, hbrkn, hprocn, h0n, h1n, hQb⟩
    apply SepWP.done hpcn hrunn
    intro hcln
    apply SepWP.weaken_pre (Entails.trans hQn (sepConj_mono_left hQb))
    have h21n : sn.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock := by
      rw [hcsn.2.2.1, hcsm.2.2.1]
      simp [arm64_norm]
    have hcsn22 : CalleeSaved22_28 s0 sn := calleeSaved22_28_trans hcs
      ⟨hcsn.2.2.2.1.trans hcsm.2.2.2.1, hcsn.2.2.2.2.1.trans hcsm.2.2.2.2.1,
        hcsn.2.2.2.2.2.1.trans hcsm.2.2.2.2.2.1,
        hcsn.2.2.2.2.2.2.1.trans hcsm.2.2.2.2.2.2.1,
        hcsn.2.2.2.2.2.2.2.1.trans hcsm.2.2.2.2.2.2.2.1,
        hcsn.2.2.2.2.2.2.2.2.1.trans hcsm.2.2.2.2.2.2.2.2.1,
        hcsn.2.2.2.2.2.2.2.2.2.1.trans hcsm.2.2.2.2.2.2.2.2.2.1,
        hcsn.2.2.2.2.2.2.2.2.2.2.2.trans hcsm.2.2.2.2.2.2.2.2.2.2.2⟩
    have hTail := free_kept_tail_env γ tp brkStart bf ivs s0 sn w5 hpcn hrunn
      (hspn.trans (hspm.trans hsp))
      (by simpa only [State.spAligned, hspn, hspm] using hal) hal0 h1n h21n hcsn22 hcln
    refine SepWP.weaken_pre ?_ (SepWP.mono hTail ?_)
    · rw [stackFrame, hspm, hsp, ← stackFrameAt_eq_memRegion (s0.sp - 48#64) 224]
      sep_entail
    · rintro sf Q _ _ ⟨hspf, hcsf, hphysf, hmemf, hbrkf, hprocf, hQ⟩
      refine ⟨hspf, hcsf, hphysf.trans (hphysn.trans hphysm),
        (congrArg Memory.perm hmemf).trans (hpermn.trans (congrArg Memory.perm hmemm)),
        hbrkf.trans (hbrkn.trans hbrkm),
        MallocngProcPreserved.trans hprocm (MallocngProcPreserved.trans hprocn hprocf), hQ⟩

end CaseStudies.AlloyRlp.Proofs.TierCFree
