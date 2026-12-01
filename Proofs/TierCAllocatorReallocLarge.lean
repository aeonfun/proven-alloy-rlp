module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocDispatchArgs
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopRead

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The real large-path dispatch joins its malloc/copy/free fallback and its
complete individual-mmap realloc body. Every decision is derived from the
owned live slot and actual request, with full initialized return resources. -/
theorem realloc_large_from_read [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit entry s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs tailBs : List (BitVec 8))
    (hLen : origBs.length ≤ oldSz) (hTail : tailBs.length = oldSz - origBs.length)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (request : Nat)
    (hold : oldSz < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 804#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (hSp : s0.sp = entry.sp - 80#64) (hAl0 : entry.sp &&& 15#64 = 0#64)
    (hCS : ReallocUntouchedCS entry s0)
    (hPhys : s0.physMemAvail = entry.physMemAvail)
    (hPerm : s0.mem.perm = entry.mem.perm) (hBrk : s0.brk = entry.brk)
    (hProc : MallocngProcPreserved entry s0)
    (hTp : entry.tpidrEl0 = tp) (hBrks : entry.brkStart = brkStart)
    (g : GroupDesc) (hg : g ∈ st.groups) (idx oldEff : Nat)
    (hi : idx < g.slots.length) (hSlot : g.slots[idx]'hi = .liveUser oldData oldSz oldEff)
    (hF : LiveUserBlockFacts st g idx oldData oldSz oldEff)
    (hRegs : ReallocReadRegs g idx oldData oldSz (BitVec.ofNat 64 request) s0)
    (h2 : s0.readReg64 .x2 = 131051#64)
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
  have hreq64 : request < 2^64 := by
    have hb := Nat.le_trans hreq hf.1
    rw [mallocngMaxAllocSize_eq] at hb
    omega
  by_cases hskip : g.sc < 48 ∨ request ≤ 131051
  · have hD := realloc_large_oop_enter s0 g idx oldData oldSz request hreq64 hF.sc_cases hskip
      hpc hrun hRegs h2
    refine SepWP.bind_sepPost hD (by simp only [emp_sepConj]; exact Entails.refl _) ?_
    rintro sm hpcm hrunm ⟨hPm, hRm⟩
    simp only [emp_sepConj]
    have hRun := realloc_oop_from_read h n sInit entry sm γ tp brkStart oldData oldSz origBs tailBs
      hLen hTail bgt ivs st request hold hreq hpcm hrunm (hPm.2.2.2.2.2.1.trans hAl)
      (hPm.2.2.2.2.1.trans hSp) hAl0
      ⟨hPm.2.2.2.2.2.2.2.2.1.trans hCS.1,
       hPm.2.2.2.2.2.2.2.2.2.1.trans hCS.2.1,
       hPm.2.2.2.2.2.2.2.2.2.2.trans hCS.2.2⟩
      (hPm.1.trans hPhys) ((congrArg Memory.perm hPm.2.1).trans hPerm) (hPm.2.2.1.trans hBrk)
      (MallocngProcPreserved.trans hProc hPm.2.2.2.1) hTp hBrks
      hRm.2.2.2.2.2.2.2.1 hRm.2.2.2.2.2.2.2.2.2.1 hRm.2.2.2.2.2.2.2.2.2.2.2.1
      (by rw [hPm.2.1]; exact hcl) hf hcost hcount hcon hcov hmap
    exact hRun
  · have hSc : g.sc = 63 := by rcases hF.sc_cases with hh | hh; exact False.elim (hskip (Or.inl hh)); exact hh
    have hLo : 131051 < request := by omega
    have hIdx0 : idx = 0 := by have hLast := (hF.sc_63_props hSc).1; have hh := hF.idx_le_last; omega
    subst idx
    apply sepWP_pure_of_sat (fun R hm =>
      satisfies_readRest_wf (Rest := ReallocSavedLo entry (entry.sp - 80#64) ∗
        ReallocSavedHi entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 720 ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ MallocngTightBlock γ oldData oldSz 16 ∗
        (oldData ↦ₛ (origBs ++ tailBs)) ∗ R)
        (Satisfies.mono (by unfold reallocReadPre; sep_entail) hm))
    rintro ⟨hCount, hwf⟩
    have hD := realloc_large_mremap_enter s0 g 0 oldData oldSz request hSc hLo hreq64 hpc hrun hRegs h2
    refine SepWP.bind_sepPost hD (by simp only [emp_sepConj]; exact Entails.refl _) ?_
    rintro sm hpcm hrunm ⟨hPm, hRm⟩
    simp only [emp_sepConj]
    rcases hPm with ⟨hPhysm, hMemm, hBrkm, hProcm, hSpm, hAlm, h25m, h26m, h27m, h28m, hVm⟩
    exact realloc_mremap_body h n sInit entry sm γ tp brkStart oldData oldSz origBs tailBs
      hLen hTail bgt ivs st request hold hreq hCount hwf g hg hi oldEff hSlot hSc hpcm hrunm
      (hAlm.trans hAl) (hSpm.trans hSp) hAl0
      ⟨h27m.trans hCS.1, h28m.trans hCS.2.1, hVm.trans hCS.2.2⟩
      (hPhysm.trans hPhys) ((congrArg Memory.perm hMemm).trans hPerm) (hBrkm.trans hBrk)
      (MallocngProcPreserved.trans hProc hProcm) hTp hBrks hLo hRm
      (by rw [hMemm]; exact hcl) hf hcost hcount hcon hcov hmap

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
