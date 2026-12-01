module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorRemapCover

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCRealloc
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Completed original post-mremap body with exact physical conservation
and the same successor roots indexing environment, no-orphan and both covers. -/
theorem realloc_s3_post_mremap_resources [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCReallocPl31.base)
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (s0 s : State) (st : MallocngSt)
    (hCount : MallocngCountIvsWF bgt ivs0 st)
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk bgt.liveCost bgt.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hIdx0 : 0 < g.slots.length)
    {p : BitVec 64} {oldSz oldEff al : Nat} (origBs tailBs : List (BitVec 8))
    (hOrigLe : origBs.length ≤ oldSz) (hTailLen : tailBs.length = oldSz - origBs.length)
    (hSlot0 : g.slots[0]'hIdx0 = .liveUser p oldSz oldEff)
    (hSc63 : g.sc = 63)
    {newBase : BitVec 64} {needed newSz : Nat}
    (errnoVal : BitVec 32)
    {Frame : SepProp}
    (hNewLo : 131051 < newSz) (hNewHi : newSz ≤ MallocngMaxAllocSize)
    (hNeedEq : needed = ((newSz + (p.toNat - (g.slotStart 0).toNat) + 4115) / 4096) * 4096)
    (hNewBaseGe : 4096 ≤ newBase.toNat) (hNewBaseAl : newBase.toNat % 4096 = 0)
    (hNewBaseFit : newBase.toNat + needed ≤ 2 ^ 48)
    (hOldRw : ∀ x, InRegion g.mem (g.maplen * 4096) x → s0.mem.perm x = some Perm.rw)
    (hPermRel :
      (newBase = g.mem ∧ needed = g.maplen * 4096 ∧ s.mem.perm = s0.mem.perm) ∨
      (∃ m1 : Memory, m1.perm = s0.mem.perm ∧
        s.mem.perm = (m1.remapRw g.mem (g.maplen * 4096) newBase needed).perm))
    (hpc : s.pc = b + 0x364#64) (hrun : s.status = .Running)
    (hbrk : s.brk = s0.brk) (hproc : MallocngProcPreserved s0 s)
    (htp0 : s0.tpidrEl0 = tp) (hbrks0 : s0.brkStart = brkStart)
    (hsp : s.sp = s0.sp - 80#64) (hal : s.spAligned = true) (hsp0 : s0.sp &&& 15#64 = 0#64)
    (hx0 : s.readReg64 .x0 = newBase)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 (p.toNat - (g.slotStart 0).toNat))
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 newSz)
    (hx22 : s.readReg64 .x22 = g.metaPtr)
    (hx24 : s.readReg64 .x24 = 0#64)
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 (newSz + (p.toNat - (g.slotStart 0).toNat) + 4115))
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 needed)
    (hcs : TierCRealloc.ReallocUntouchedCS s0 s)
    (sInit : State) (staticIvs : List (BitVec 64 × Nat))
    (hCon : physPlusRw s = physPlusRw sInit)
    (hCov : HeapRwCover sInit.mem s0.mem ivs0)
    (hMap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ ivs0) a)
    (hCan : (s0.mem.unmapNonFrozen g.mem (g.maplen * 4096)).canMap newBase needed = true) :
    let sp1 := s0.sp - 80#64
    let bf := mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt
    let keptBs := origBs.take newSz
    let bsRemap0 := (mkSc63OldMapBs st.byteVal g p oldSz (origBs ++ tailBs)).take needed ++
      List.replicate (needed - g.maplen * 4096) 0#8
    SepWP (tierCReallocPC31.rebase b (fun _ => none)) (s0.readReg64 .x30) s
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ (newBase ↦ₛ bsRemap0) ∗
       (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ memMapped newBase needed ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗
        MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
        (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        MallocngTightBlock γ p oldSz al ∗ Frame))
      (fun sf Pf => ∃ roots : List (BitVec 64 × Nat),
        sf.physMemAvail = s.physMemAvail ∧ physPlusRw sf = physPlusRw sInit ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) ∧
        ∃ newQ : BitVec 64,
          sf.mem.perm = s.mem.perm ∧ sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
          sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ sf.readReg64 .x0 = newQ ∧
          (Pf ⊢ ⌜MallocngNoOrphanMappings ivs0 roots s0.mem sf.mem⌝ ∗ stackFrame s0 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf roots sf ∗
            ⌜(MallocngTightInitBlock γ al).pureWf newQ (newSz, keptBs)⌝ ∗
            (MallocngTightInitBlock γ al).interp newQ (newSz, keptBs) ∗ Frame)) := by
  intro sp1 bf keptBs bsRemap0
  have hRun := TierCPureReallocMremap.realloc_s3_post_mremap_physical
    (Frame := Frame) (al := al) hb γ tp brkStart bgt ivs0 s0 s st hCount hwf hg hIdx0 origBs tailBs
    hOrigLe hTailLen hSlot0 hSc63 errnoVal hNewLo hNewHi hNeedEq hNewBaseGe hNewBaseAl
    hNewBaseFit hOldRw hPermRel hpc hrun hbrk hproc htp0 hbrks0 hsp hal hsp0
    hx0 hx20 hx21 hx22 hx24 hx25 hx26 hcs
  refine SepWP.seq hRun ?_
  rintro sf Q hpcf hrunf ⟨hPres, newQ, hPerm, hBrk, hProc, hSp, hCS, h0, hQ⟩
  apply SepWP.weaken_pre hQ
  unfold MallocngPostEnv
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro roots
  wp_focus_pure; intro hNo
  have hCover : HeapRwCover sInit.mem sf.mem roots ∧
      (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (staticIvs ++ roots) a) := by
    rcases hPermRel with ⟨_, _, hEq⟩ | ⟨m1, h1, hRemap⟩
    · have hp := hPerm.trans hEq
      exact ⟨heapRwCover_noOrphan_perm _ _ _ _ _ hp hCov hNo,
        heapMappedCover_noOrphan_perm _ _ staticIvs _ _ hp hMap hNo⟩
    · have hp : sf.mem.perm = (s0.mem.remapRw g.mem (g.maplen * 4096) newBase needed).perm := by
        funext a
        rw [hPerm, hRemap, Memory.perm_remapRw_raw, Memory.perm_remapRw_raw, h1]
      have hPos : 0 < g.maplen := ((hwf.groups_wf g hg).2.2.2.1 hSc63).2.1
      have hOld : ∀ a, InRegion g.mem (g.maplen * 4096) a → MallocngInIntervals ivs0 a := by
        intro a ha
        refine ⟨(g.mem, g.maplen * 4096), ?_, ha⟩
        rw [hCount.2.2.1]
        have hm : (g.mem, g.maplen * 4096) ∈
            (st.groups.filter fun gx => decide (0 < gx.maplen)).map
              (fun gx => (gx.mem, gx.maplen * 4096)) := by
          exact List.mem_map.mpr ⟨g, by simp [hg, hPos], rfl⟩
        simp only [dynamicRootRegions, List.mem_append, hm, or_true, true_or]
      exact remap_current_resources staticIvs ivs0 roots hp hCan hOld hNo hCov hMap
  apply SepWP.done hpcf hrunf
  refine ⟨roots, hPres.2.2.2.2.1, ?_, hCover.1, hCover.2,
    newQ, hPerm, hBrk, hProc, hSp, hCS, h0, ?_⟩
  · unfold physPlusRw
    rw [hPres.2.2.2.2.1, rwBytes_congr (congrFun hPerm)]
    exact hCon
  · apply Entails.pure_right hNo
    sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
