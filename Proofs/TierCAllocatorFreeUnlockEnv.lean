module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRetiredEnv

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Stock unlock transports the full concrete allocator environment to the
original retirement-length test, preserving both returned values exactly. -/
theorem free_unlock_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) (addr len : BitVec 64)
    (hpc : s.pc = tierCFreePl24.base + 708#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (h0 : s.readReg64 .x0 = addr) (h1 : s.readReg64 .x1 = len)
    (h21 : s.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 724#64) s
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs s)
      (fun sf Q => sf.sp = s.sp ∧
        CalleeSavedPreserved ((s.writeReg64 .x19 len).writeReg64 .x20 addr) sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧ sf.mem = s.mem ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.readReg64 .x19 = len ∧ sf.readReg64 .x20 = addr ∧
        (Q ⊢ MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs sf)) := by
  unfold MallocngEnv
  wp_focus_pure; rintro ⟨htp, hbrks⟩
  change SepWP _ _ _ (MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart s.brk bf ivs) _ _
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
  refine SepWP.weaken_pre (P' := (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ Rest)
    (by dsimp only [Rest]; sep_entail) ?_
  refine SepWP.mono (heapVecU8_frame
    (free_unlock_enter s addr len hpc hrun hal h0 h1 h21 hcl) (F := Rest)) ?_
  rintro sf Q _ _ ⟨Qr, ⟨he, hQr⟩, hQ⟩
  rcases he with ⟨hspf, hcsf, hprocf, hbrkf, hmemf, hphysf, h19f, h20f⟩
  refine ⟨hspf, hcsf, hprocf, hbrkf, hmemf, hphysf, h19f, h20f, Entails.trans hQ ?_⟩
  apply Entails.trans (sepConj_mono_left hQr)
  apply Entails.trans (Q :=
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st ∗
      MallocngRuntime tierCEnframeStoreAddrs tp)) ?_
    (pack_free_env γ tp brkStart bf ivs st sf
      (hprocf.2.2.1.trans htp) (hprocf.2.2.2.1.trans hbrks) hCnt)
  dsimp only [Rest, MallocngCoreStA, MallocngCoreStInflightA]
  rw [hbrkf, pure_sepConj_of_true hwf]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFree
