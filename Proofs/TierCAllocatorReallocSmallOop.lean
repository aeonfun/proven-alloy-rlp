module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocDispatchArgs
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopRead

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete original available-capacity/size-class-mismatch path through
funded malloc/copy/free and realloc RET. The actual class calculator may
clobber scratch registers; only its proved surviving arguments are used. -/
theorem realloc_small_oop [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (request : Nat)
    (hold : oldSz < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (g : GroupDesc) (idx : Nat) (oldEff : Nat)
    (hF : LiveUserBlockFacts st g idx oldData oldSz oldEff)
    (hNew : request ≤ 131051) (hFit : oldData.toNat + request ≤ (g.slotEnd idx).toNat)
    (hSkip : sizeToClassUnits ((request + 3) / 16) + 1 < g.sc)
    (hRegs : ReallocReadRegs g idx oldData oldSz (BitVec.ofNat 64 request) s0)
    (hpc : s0.pc = tierCReallocPl31.base + 440#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldSz)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw entry = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem entry.mem ivs)
    (hmap : ∀ a, (entry.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720 ∗
        reallocReadPre tierCEnframeStoreAddrs st
          (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
            MallocngTightBlock γ oldData oldSz 16 ∗ (oldData ↦ₛ (origBs ++ tailBs))))
      (fun sf Q => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved entry sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
          sf.readReg64 .x0 = data ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots entry.mem sf.mem⌝ ∗
            stackFrame entry 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, origBs)) request bgt) roots sf ∗
            ⌜(MallocngTightInitBlock γ 16).pureWf data (request, origBs.take request)⌝ ∗
            (MallocngTightInitBlock γ 16).interp data (request, origBs.take request))) := by
  have hfitmin : request ≤ min ((g.slotEnd idx).toNat - oldData.toNat) 131051 := by omega
  have hD := realloc_dispatch s0 g idx oldData oldSz request (by omega) hpc hrun hRegs
  dsimp only at hD
  rw [if_pos hfitmin] at hD
  refine SepWP.bind_sepPost hD (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sd hpcd hrund ⟨hPD, hRD⟩
  simp only [emp_sepConj]
  rcases hRD with ⟨h0d, h1d, h3d, h4d, h5d, h6d, h7d, h19d, h20d, h21d, h22d, h23d, h24d⟩
  have hClass := realloc_sizeToClass_ok (oom := fun _ => ⌜False⌝) rfl rfl hNew hpcd hrund h21d
    (Rest := ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
      stackFrameAt (entry.sp - 80#64) 720 ∗
      (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
      MallocngTightBlock γ oldData oldSz 16 ∗ (oldData ↦ₛ (origBs ++ tailBs)))
  refine SepWP.weaken_pre (by unfold reallocReadPre; sep_entail) (SepWP.seq hClass ?_)
  rintro sc Qc hpcc hrunc ⟨⟨hPC, h2c, h3c, h4c, h5c, h6c, h19c, h20c, h21c, h22c, h23c, h24c⟩, hQc⟩
  apply SepWP.weaken_pre hQc
  have hE := realloc_class_oop_regs sc g.sc request hNew hF.sc_cases hSkip hpcc hrunc
    (h6c.trans h6d) h2c
  refine SepWP.bind_sepPost hE (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sm hpcm hrunm ⟨hPE, h19m, h21m, h23m⟩
  simp only [emp_sepConj]
  have hP := reallocReadPres_trans hPD (reallocReadPres_trans hPC hPE)
  rcases hP with ⟨hphys, hmem, hbrk, hproc, hsp, hal, h25, h26, h27, h28, hv⟩
  have hRun := realloc_oop_from_read h n sInit entry sm γ tp brkStart oldData oldSz origBs tailBs
    hLen hTail bgt ivs st request hold hreq hpcm hrunm (hal.trans hAl) (hsp.trans hSp) hAl0
    ⟨h27.trans hCS.1, h28.trans hCS.2.1, hv.trans hCS.2.2⟩
    (hphys.trans hPhys) ((congrArg Memory.perm hmem).trans hPerm) (hbrk.trans hBrk)
    (MallocngProcPreserved.trans hProc hproc) hTp hBrks
    (h19m.trans (h19c.trans h19d)) (h21m.trans h21c) (h23m.trans (h23c.trans h23d))
    (by rw [hmem]; exact hcl) hf hcost hcount hcon hcov hmap
  apply SepWP.weaken_pre ?_ hRun
  unfold reallocReadPre
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
