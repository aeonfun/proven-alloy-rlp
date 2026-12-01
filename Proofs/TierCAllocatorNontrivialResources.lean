module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFreeFull
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCFree
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete original nontrivial_free with its exact successor environment,
physical preservation and returned retirement region. The retired region stays
separately owned until the caller executes the original optional munmap. -/
theorem nontrivial_full_resources [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (g : GroupDesc) (idx : Nat) (s0 : State)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hCnt : MallocngCountIvsWF bf ivs st)
    (hpc : s0.pc = tierCNfPl23.base) (hrun : s0.status = .Running) (hal : s0.spAligned = true)
    (htp : s0.tpidrEl0 = tp) (hbrks : s0.brkStart = brkStart)
    (h0 : s0.readReg64 .x0 = g.metaPtr) (h1 : s0.readReg64 .x1 = BitVec.ofNat 64 idx) :
    SepWP (tierCNfPC23.rebase tierCNfPl23.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s0.brk bf.liveCost bf.peakCost st ∗
        stackFrame s0 224 ∗ MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ ∃∗ st' : MallocngSt, ⌜MallocngProcPreserved s0 sf⌝ ∗ stackFrame s0 224 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf (dynamicRootRegions st') sf ∗
          NfRetSep st st' (sf.readReg64 .x0) (sf.readReg64 .x1))) := by
  have hRaw := TierCPureNf.nontrivial_full_raw γ brkStart bf st g idx s0 hg hi hs
    hpc hrun hal h0 h1
  refine SepWP.weaken_pre (by sep_entail)
    (SepWP.mono (heapVecU8_frame hRaw (F := MallocngRuntime tierCEnframeStoreAddrs tp)) ?_)
  rintro sf Q _ _ ⟨Qr, ⟨hPres, hspf, hcsf, hQr⟩, hQ⟩
  refine ⟨hPres, hspf, hcsf, Entails.trans hQ ?_⟩
  apply Entails.trans (sepConj_mono_left hQr)
  dsimp only [nontrivialFreeFuelPlainSpec]
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_mono; intro st'
  simp only [sepConj_assoc]
  apply Entails.pure_left
  rintro ⟨hProc, hBrk, hTp, hPerm, hRes, hMa, hCount, hDynLen, hGrp⟩
  have hCnt' : MallocngCountIvsWF bf (dynamicRootRegions st') st' := by
    refine ⟨hCnt.1, Nat.le_trans hCount hCnt.2.1, rfl, ?_, ?_, hGrp _ hCnt.2.2.2.2.2⟩
    · rw [hCnt.2.2.1] at hCnt
      exact Nat.le_trans hDynLen hCnt.2.2.2.1
    · rw [hMa]
      exact hCnt.2.2.2.2.1
  apply Entails.pure_right hProc
  apply Entails.trans (Q := stackFrame s0 224 ∗
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ∗
    NfRetSep st st' (sf.readReg64 .x0) (sf.readReg64 .x1)) ?_
    (sepConj_mono_right (sepConj_mono_left
      (pack_free_env γ tp brkStart bf (dynamicRootRegions st') st' sf
        (hProc.2.2.1.trans htp) (hProc.2.2.2.1.trans hbrks) hCnt')))
  rw [hBrk]
  rw [stackFrameAt_eq_memRegion s0.sp 224]
  dsimp only [stackFrame, MallocngCoreStA]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFreeFull
