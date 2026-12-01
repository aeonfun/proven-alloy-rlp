module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOwned

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The original realloc implementation from entry through complete metadata,
nominal-size and canary validation, starting only from owned caller resources.
Both header formats, every size class, arbitrary initialized prefixes and all
five real stack stores are included. No allocator premise is used. -/
theorem realloc_prefix [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State) (p newSize : BitVec 64)
    (oldSz : Nat) (origBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf p (oldSz, origBs))
    (hn : newSize.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tierCReallocPl31.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = p) (h1 : s0.readReg64 .x1 = newSize) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 0x1b8#64) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        (MallocngTightInitBlock γ 16).interp p (oldSz, origBs) ∗ stackFrame s0 800)
      (fun sf Q => sf.sp = s0.sp - 80#64 ∧ sf.spAligned = true ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧ ReallocUntouchedCS s0 sf ∧
        s0.tpidrEl0 = tp ∧ s0.brkStart = brkStart ∧
        ∃ st : MallocngSt, ∃ g : GroupDesc, ∃ idx oldEff : Nat, ∃ tailBs : List (BitVec 8),
          g ∈ st.groups ∧
          (∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .liveUser p oldSz oldEff) ∧
          LiveUserBlockFacts st g idx p oldSz oldEff ∧ st.liveMap.ov p = 0 ∧
          tailBs.length = oldSz - origBs.length ∧ ReallocReadRegs g idx p oldSz newSize sf ∧
          (Q ⊢ ReallocSavedLo s0 (s0.sp - 80#64) ∗ ReallocSavedHi s0 (s0.sp - 80#64) ∗
            stackFrameAt (s0.sp - 80#64) 720 ∗ reallocReadPre tierCEnframeStoreAddrs st
              (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart s0.brk bgt ivs st ∗
                MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs))))) := by
  refine SepWP.bind_sepPost (realloc_enter s0 p newSize hWf.1 hWf.2.1 hn hpc hrun hal h0 h1)
    (F := MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
      (MallocngTightInitBlock γ 16).interp p (oldSz, origBs)) (by sep_entail) ?_
  rintro sm hpcm hrunm ⟨hspm, halm, hpermm, hphysm, hbrkm, hprocm, hcsm, h19m, h21m⟩
  have hEnv : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 =
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs sm := by
    unfold MallocngEnv
    rw [hbrkm, hprocm.2.2.1, hprocm.2.2.2.1]
  have hRead := realloc_owned_read γ tp brkStart bgt ivs sm p newSize oldSz origBs hWf
    hpcm hrunm h19m h21m
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hRead
    (F := ReallocSavedLo s0 (s0.sp - 80#64) ∗ ReallocSavedHi s0 (s0.sp - 80#64) ∗
      stackFrameAt (s0.sp - 80#64) 720))) ?_
  · rw [hEnv]
    sep_entail
  · rintro sf Q _ _ ⟨Qr, ⟨hPres, htp, hbrks, st, g, idx, oldEff, tailBs,
      hg, hs, hF, hov, hTail, hRegs, hQr⟩, hQ⟩
    rcases hPres with ⟨hphys, hmem, hbrk, hproc, hsp, hal, h25, h26, h27, h28, hv⟩
    refine ⟨hsp.trans hspm, hal.trans halm, (congrArg Memory.perm hmem).trans hpermm,
      hphys.trans hphysm, hbrk.trans hbrkm, MallocngProcPreserved.trans hprocm hproc,
      ⟨h27.trans hcsm.1, h28.trans hcsm.2.1, hv.trans hcsm.2.2⟩,
      hprocm.2.2.1.symm.trans htp, hprocm.2.2.2.1.symm.trans hbrks,
      st, g, idx, oldEff, tailBs, hg, hs, hF, hov, hTail, hRegs, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left hQr)
    rw [hbrkm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
