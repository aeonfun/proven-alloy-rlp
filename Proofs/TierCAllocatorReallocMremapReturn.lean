module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCRealloc
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The successful real mmap-realloc continuation returns the same exact
initialized ownership, roots, resource cover and reserve post as the actual
out-of-place path. Block bounds come from the returned tight token. -/
theorem realloc_mremap_return [RlpTierCHeapPlaced] (h : HeapContext) (n : TierCFundingProfile)
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (s0 s : State) (st : MallocngSt)
    (hCount : MallocngCountIvsWF bgt ivs0 st)
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk bgt.liveCost bgt.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hIdx0 : 0 < g.slots.length)
    {p : BitVec 64} {oldSz oldEff : Nat} (origBs tailBs : List (BitVec 8))
    (hOrigLe : origBs.length ≤ oldSz) (hTailLen : tailBs.length = oldSz - origBs.length)
    (hSlot0 : g.slots[0]'hIdx0 = .liveUser p oldSz oldEff)
    (hSc63 : g.sc = 63)
    {newBase : BitVec 64} {needed newSz : Nat}
    (errnoVal : BitVec 32)
    (hNewLo : 131051 < newSz) (hNewHi : newSz ≤ MallocngMaxAllocSize)
    (hNeedEq : needed = ((newSz + (p.toNat - (g.slotStart 0).toNat) + 4115) / 4096) * 4096)
    (hNewBaseGe : 4096 ≤ newBase.toNat) (hNewBaseAl : newBase.toNat % 4096 = 0)
    (hNewBaseFit : newBase.toNat + needed ≤ 2 ^ 48)
    (hOldRw : ∀ x, InRegion g.mem (g.maplen * 4096) x → s0.mem.perm x = some Perm.rw)
    (hPermRel :
      (newBase = g.mem ∧ needed = g.maplen * 4096 ∧ s.mem.perm = s0.mem.perm) ∨
      (∃ m1 : Memory, m1.perm = s0.mem.perm ∧
        s.mem.perm = (m1.remapRw g.mem (g.maplen * 4096) newBase needed).perm))
    (hpc : s.pc = tierCReallocPl31.base + 860#64) (hrun : s.status = .Running)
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
    (sInit : State) 
    (hCon : physPlusRw s = physPlusRw sInit)
    (hCov : HeapRwCover sInit.mem s0.mem ivs0)
    (hMap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs0) a)
    (hCan : (s0.mem.unmapNonFrozen g.mem (g.maplen * 4096)).canMap newBase needed = true)
    (hReserve : tierCFundingStepReserve h n ≤ s.physMemAvail) :
    let sp1 := s0.sp - 80#64
    let bf := mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt
    let keptBs := origBs.take newSz
    let bsRemap0 := (mkSc63OldMapBs st.byteVal g p oldSz (origBs ++ tailBs)).take needed ++
      List.replicate (needed - g.maplen * 4096) 0#8
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (s0.readReg64 .x30) s
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ (newBase ↦ₛ bsRemap0) ∗
       (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ memMapped newBase needed ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗
        MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
        (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        MallocngTightBlock γ p oldSz 16))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data newSz ∧
          sf.readReg64 .x0 = data ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs0 roots s0.mem sf.mem⌝ ∗
            stackFrame s0 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, origBs)) newSz bgt) roots sf ∗
            ⌜(MallocngTightInitBlock γ 16).pureWf data (newSz, origBs.take newSz)⌝ ∗
            (MallocngTightInitBlock γ 16).interp data (newSz, origBs.take newSz))) := by
  intro sp1 bf keptBs bsRemap0
  have hRun := realloc_mremap_success (al := 16) (Frame := emp) rfl
    γ tp brkStart bgt ivs0 s0 s st hCount hwf hg hIdx0 origBs tailBs
    hOrigLe hTailLen hSlot0 hSc63 errnoVal hNewLo hNewHi hNeedEq hNewBaseGe hNewBaseAl
    hNewBaseFit hOldRw hPermRel hpc hrun hbrk hproc htp0 hbrks0 hsp hal hsp0
    hx0 hx20 hx21 hx22 hx24 hx25 hx26 hcs sInit h.staticIvs hCon hCov hMap hCan
  simp only [sepConj_emp] at hRun
  refine SepWP.seq hRun ?_
  rintro sf Q hpcf hrunf ⟨roots, hPhys, hConf, hCovf, hMapf, data, hPerm, hBrk, hProc, hSp, hCS, h0, hQ⟩
  apply SepWP.weaken_pre hQ
  wp_focus_pure; intro hNo
  wp_focus_pure; intro hPure
  apply SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_right
    (tightInitBlock_wf γ 16 data newSz keptBs)))
  wp_focus_pure; intro hWf
  apply SepWP.done hpcf hrunf
  refine ⟨hSp, hCS, hProc, hConf, (by rw [hPhys]; exact hReserve),
    roots, hCovf, ?_, data, hWf, h0, ?_⟩
  · exact hMapf
  · apply Entails.pure_right hNo
    apply Entails.trans (Q := stackFrame s0 800 ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf roots sf ∗
      ⌜(MallocngTightInitBlock γ 16).pureWf data (newSz, keptBs)⌝ ∗
      (MallocngTightInitBlock γ 16).interp data (newSz, keptBs))
      (by rw [pure_sepConj_of_true hPure]; exact Entails.refl _)
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
