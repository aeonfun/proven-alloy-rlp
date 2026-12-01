module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original class comparison and complete in-place return, preserving the
physical reserve as well as the exact initialized prefix and tight token. -/
theorem realloc_small_finish [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (entry s0 : State) (st : MallocngSt)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hIdx : idx < g.slots.length)
    {p : BitVec 64} {oldSz oldEff newSz : Nat} (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (hSlot : g.slots[idx]'hIdx = .liveUser p oldSz oldEff)
    (hF : LiveUserBlockFacts st g idx p oldSz oldEff)
    (hNew : newSz ≤ 131051) (hFit : p.toNat + newSz ≤ (g.slotEnd idx).toNat)
    (hSc : g.sc ≤ sizeToClassUnits ((newSz + 3) / 16) + 1)
    (hpc : s0.pc = tierCReallocPl31.base + 0x258#64) (hrun : s0.status = .Running)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (hSp : s0.sp = entry.sp - 80#64) (hAl : s0.spAligned = true)
    (hSp0 : entry.sp &&& 15#64 = 0#64)
    (h2 : s0.readReg32 .x2 = BitVec.ofNat 32 (sizeToClassUnits ((newSz + 3) / 16) + 1))
    (h3 : s0.readReg64 .x3 = BitVec.ofNat 64 ((g.slotEnd idx).toNat - p.toNat))
    (h4 : s0.readReg64 .x4 = (BitVec.ofNat 32 idx).zeroExtend 64)
    (h5 : s0.readReg64 .x5 = g.slotEnd idx)
    (h6 : s0.readReg64 .x6 = BitVec.ofNat 64 g.sc)
    (h19 : s0.readReg64 .x19 = p) (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 newSz)
    (hCS : ReallocUntouchedCS entry s0) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720 ∗ MallocngRoTablesAt tierCEnframeStoreAddrs ∗
        (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
        MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs)))
      (fun sf Q => sf.physMemAvail = entry.physMemAvail ∧ sf.mem.perm = entry.mem.perm ∧
        sf.brk = entry.brk ∧ MallocngProcPreserved entry sf ∧
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ sf.readReg64 .x0 = p ∧
        (Q ⊢ stackFrame entry 800 ∗ MallocngPostEnv mallocngIface γ tierCEnframeStoreAddrs
            tp brkStart (mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt) ivs entry sf ∗
          ⌜(MallocngTightInitBlock γ 16).pureWf p (newSz, origBs.take newSz)⌝ ∗
          (MallocngTightInitBlock γ 16).interp p (newSz, origBs.take newSz))) := by
  have hSc31 : g.sc < 2^31 := by rcases hF.sc_cases with h | h <;> omega
  have hUnits := sizeToClassUnits_lt_48 (u := (newSz + 3) / 16) (by omega)
  have hCmp : (BitVec.ofNat 32 g.sc).sle
      (BitVec.ofNat 32 (sizeToClassUnits ((newSz + 3) / 16) + 1)) = true := by
    rw [bv32_sle_iff_of_lt31 hSc31 (by omega), decide_eq_true_eq]
    exact hSc
  have hTr : (BitVec.ofNat 64 g.sc).truncate 32 = BitVec.ofNat 32 g.sc := by bv_omega
  have h6w : s0.readReg32 .x6 = BitVec.ofNat 32 g.sc := by
    simpa only [State.readReg32, h6, hTr]
  simp only [State.readReg32, Reg.x2] at h2
  wp_step
  wp_step
  apply sepWP_bind_state
  intro sm hs
  have hRun := realloc_stage2_inplace_ok (al := 16) rfl γ tp brkStart bgt ivs entry sm st
    hg hIdx origBs tailBs hLen hTail hSlot hNew hFit hSc (Frame := emp) (oom := fun _ => ⌜False⌝)
    (by rw [hs]; simp only [arm64_norm, h2, hCmp, ↓reduceIte]) (by rw [hs]; simp only [arm64_norm, hrun])
    (by rw [hs]; simpa only [arm64_norm] using hPhys)
    (by rw [hs]; simpa only [arm64_norm] using hPerm)
    (by rw [hs]; simpa only [arm64_norm] using hBrk)
    (by rw [hs]; simpa only [MallocngProcPreserved, arm64_norm] using hProc)
    hTp hBrks (by rw [hs]; simpa only [arm64_norm] using hSp)
    (by rw [hs]; simpa only [State.spAligned, arm64_norm] using hAl) hSp0
    (by rw [hs]; simpa only [arm64_norm] using h3)
    (by rw [hs]; simpa only [arm64_norm] using h4)
    (by rw [hs]; simpa only [arm64_norm] using h5)
    (by rw [hs]; simpa only [arm64_norm] using h19)
    (by rw [hs]; simpa only [arm64_norm] using h21)
    (by rw [hs]; simpa only [ReallocUntouchedCS, arm64_norm] using hCS)
  simpa only [sepConj_emp] using hRun

/-- Complete original fit/size-class/in-place path through actual RET. All
spatial resources and physical facts are threaded from the read cutpoint. -/
theorem realloc_small_fit [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (entry s0 : State) (st : MallocngSt)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hIdx : idx < g.slots.length)
    {p : BitVec 64} {oldSz oldEff newSz : Nat} (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (hSlot : g.slots[idx]'hIdx = .liveUser p oldSz oldEff)
    (hF : LiveUserBlockFacts st g idx p oldSz oldEff)
    (hNew : newSz ≤ 131051) (hFit : p.toNat + newSz ≤ (g.slotEnd idx).toNat)
    (hSc : g.sc ≤ sizeToClassUnits ((newSz + 3) / 16) + 1)
    (hpc : s0.pc = tierCReallocPl31.base + 0x1b8#64) (hrun : s0.status = .Running)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (hSp : s0.sp = entry.sp - 80#64) (hAl : s0.spAligned = true)
    (hSp0 : entry.sp &&& 15#64 = 0#64)
    (hRegs : ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) s0)
    (hCS : ReallocUntouchedCS entry s0) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720 ∗ MallocngRoTablesAt tierCEnframeStoreAddrs ∗
        (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
        MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs)))
      (fun sf Q => sf.physMemAvail = entry.physMemAvail ∧ sf.mem.perm = entry.mem.perm ∧
        sf.brk = entry.brk ∧ MallocngProcPreserved entry sf ∧
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ sf.readReg64 .x0 = p ∧
        (Q ⊢ stackFrame entry 800 ∗ MallocngPostEnv mallocngIface γ tierCEnframeStoreAddrs
            tp brkStart (mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt) ivs entry sf ∗
          ⌜(MallocngTightInitBlock γ 16).pureWf p (newSz, origBs.take newSz)⌝ ∗
          (MallocngTightInitBlock γ 16).interp p (newSz, origBs.take newSz))) := by
  have hnew64 : newSz < 2^64 := by omega
  have hfitmin : newSz ≤ min ((g.slotEnd idx).toNat - p.toNat) 131051 := by omega
  have hD := realloc_dispatch s0 g idx p oldSz newSz hnew64 hpc hrun hRegs
  dsimp only at hD
  rw [if_pos hfitmin] at hD
  refine SepWP.bind_sepPost hD
    (F := ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
      stackFrameAt (entry.sp - 80#64) 720 ∗ MallocngRoTablesAt tierCEnframeStoreAddrs ∗
      (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
      MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs)))
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sd hpcd hrund ⟨hPD, hRD⟩
  rcases hRD with ⟨h0d, h1d, h3d, h4d, h5d, h6d, h7d, h19d, h20d, h21d, h22d, h23d, h24d⟩
  have hClass := realloc_sizeToClass_ok rfl rfl hNew hpcd hrund h21d
    (Rest := ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
      stackFrameAt (entry.sp - 80#64) 720 ∗
      (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
      MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs)))
    (oom := fun _ => ⌜False⌝)
  refine SepWP.weaken_pre (by sep_entail) (SepWP.seq hClass ?_)
  rintro sc Qc hpcc hrunc ⟨⟨hPC, h2c, h3c, h4c, h5c, h6c, h19c, h20c, h21c, h22c, h23c, h24c⟩, hQc⟩
  have hP := reallocReadPres_trans hPD hPC
  rcases hP with ⟨hphys, hmem, hbrk, hproc, hsp, hal, h25, h26, h27, h28, hv⟩
  have hRun := realloc_small_finish γ tp brkStart bgt ivs entry sc st hg hIdx origBs tailBs
    hLen hTail hSlot hF hNew hFit hSc hpcc hrunc
    (hphys.trans hPhys) ((congrArg Memory.perm hmem).trans hPerm) (hbrk.trans hBrk)
    (MallocngProcPreserved.trans hProc hproc) hTp hBrks (hsp.trans hSp) (hal.trans hAl) hSp0
    h2c (h3c.trans h3d) (h4c.trans h4d) (h5c.trans h5d) (h6c.trans h6d)
    (h19c.trans h19d) h21c
    ⟨h27.trans hCS.1, h28.trans hCS.2.1, hv.trans hCS.2.2⟩
  apply SepWP.weaken_pre (Entails.trans hQc ?_) hRun
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
