module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeKeptReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual unlock and zero-length return preserve the complete concrete
allocator environment at the exact same current roots. -/
theorem free_kept_tail_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 s : State) (w5 : BitVec 64)
    (hpc : s.pc = tierCFreePl24.base + 708#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (h1 : s.readReg64 .x1 = 0#64) (h21 : s.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock)
    (hcs : CalleeSaved22_28 s0 s)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs s ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧
        MallocngProcPreserved s sf ∧
        (Q ⊢ stackFrame s0 272 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs sf)) := by
  unfold MallocngEnv
  wp_focus_pure; rintro ⟨htp, hbrks⟩
  change SepWP _ _ _ ((MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart s.brk bf ivs) ∗ _) _ _
  rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro st
  wp_focus_pure; intro hCnt
  unfold MallocngCoreStA MallocngCoreStInflightA
  wp_focus_pure; intro hwf
  let Rest := MallocngRoTablesA tierCEnframeStoreAddrs ∗
    MallocngLiveAuth γ st.liveMap ∗
    (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
    ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngRuntime tierCEnframeStoreAddrs tp
  refine SepWP.weaken_pre (P' := (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ Rest ∗
    stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
    (by dsimp only [Rest]; sep_entail) ?_
  refine SepWP.mono (free_kept_tail s0 s w5 Rest hpc hrun hsp hal hal0 h1 h21 hcs hcl) ?_
  rintro sf Q _ _ ⟨hspf, hcsf, hphysf, hmemf, hbrkf, hprocf, hQ⟩
  refine ⟨hspf, hcsf, hphysf, hmemf, hbrkf, hprocf, Entails.trans hQ ?_⟩
  apply Entails.trans (Q := stackFrame s0 272 ∗
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st ∗
      MallocngRuntime tierCEnframeStoreAddrs tp)) ?_
    (sepConj_mono_right (pack_free_env γ tp brkStart bf ivs st sf
      (hprocf.2.2.1.trans htp) (hprocf.2.2.2.1.trans hbrks) hCnt))
  dsimp only [Rest, MallocngCoreStA, MallocngCoreStInflightA]
  rw [hbrkf, pure_sepConj_of_true hwf]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFree
