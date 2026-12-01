module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorPostEnvResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete original in-place realloc through RET, with the exact successor
environment roots indexing both current RW and mapped coverage. The global
physical conservation equation follows the actual permission/physical proof.
No allocator premise, final input restriction or independent resource model. -/
theorem realloc_small_fit_resources [RlpTierCHeapPlaced]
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
    (hCS : ReallocUntouchedCS entry s0)
    (sInit : State) (staticIvs : List (BitVec 64 × Nat))
    (hCon : physPlusRw entry = physPlusRw sInit)
    (hCov : HeapRwCover sInit.mem entry.mem ivs)
    (hMap : ∀ a, (entry.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (entry.readReg64 .lr) s0
      (ReallocSavedLo entry (entry.sp - 80#64) ∗ ReallocSavedHi entry (entry.sp - 80#64) ∗
        stackFrameAt (entry.sp - 80#64) 720 ∗ MallocngRoTablesAt tierCEnframeStoreAddrs ∗
        (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart entry.brk bgt ivs st ∗
        MallocngTightBlock γ p oldSz 16 ∗ (p ↦ₛ (origBs ++ tailBs)))
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat),
        sf.physMemAvail = entry.physMemAvail ∧ sf.mem.perm = entry.mem.perm ∧
        sf.brk = entry.brk ∧ MallocngProcPreserved entry sf ∧
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ sf.readReg64 .x0 = p ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) ∧
        (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots entry.mem sf.mem⌝ ∗
          stackFrame entry 800 ∗ MallocngEnv mallocngIface γ tierCEnframeStoreAddrs
            tp brkStart (mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt) roots sf ∗
          ⌜(MallocngTightInitBlock γ 16).pureWf p (newSz, origBs.take newSz)⌝ ∗
          (MallocngTightInitBlock γ 16).interp p (newSz, origBs.take newSz))) := by
  have hRun := realloc_small_fit γ tp brkStart bgt ivs entry s0 st hg hIdx origBs tailBs
    hLen hTail hSlot hF hNew hFit hSc hpc hrun hPhys hPerm hBrk hProc hTp hBrks
    hSp hAl hSp0 hRegs hCS
  refine SepWP.seq hRun ?_
  rintro sf Q hpcf hrunf ⟨hPhysf, hPermf, hBrkf, hProcf, hSpf, hCSf, h0f, hQ⟩
  apply SepWP.weaken_pre hQ
  unfold MallocngPostEnv
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro roots
  wp_focus_pure; intro hNo
  apply SepWP.done hpcf hrunf
  refine ⟨roots, hPhysf, hPermf, hBrkf, hProcf, hSpf, hCSf, h0f,
    (by unfold physPlusRw; rw [hPhysf, rwBytes_congr (congrFun hPermf)]; exact hCon),
    heapRwCover_noOrphan_perm sInit.mem entry.mem sf.mem ivs roots hPermf hCov hNo,
    heapMappedCover_noOrphan_perm entry.mem sf.mem staticIvs ivs roots hPermf hMap hNo, ?_⟩
  apply Entails.pure_right hNo
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
