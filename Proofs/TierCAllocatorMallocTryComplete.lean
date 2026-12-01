module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSlowComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocTrySlow
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallFastComplete
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- All real available-slot/fallback tests from malloc+336, then either the
original fast enframe or full recursive alloc_slot and original malloc return.
Actual head validity and every claimed-slot/resource fact are derived. -/
theorem tierCAllocatorVm_malloc_try_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit saved s : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (sc req : Nat)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hSc2 : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req 16)
    (hSc24 : sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (htp : saved.tpidrEl0 = tp) (hbrkStart : saved.brkStart = brkStart)
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (hsp : s.sp = saved.sp - 80#64) (hal : saved.spAligned = true)
    (hProc : MallocngProcPreserved saved s) (hCS : MallocImplUntouchedCS saved s)
    (hPerm : s.mem.perm = saved.mem.perm)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (ha : sc < st.ctx.active.length)
    (hx22 : s.readReg64 .x22 = st.ctx.active[sc]'ha)
    (hx24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
      (saved.readReg64 .lr) s
      (MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req saved sf roots))
      (fun _ => ⌜False⌝) := by
  let Pre := MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗
    MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
    MallocngRuntime tierCEnframeStoreAddrs tp
  let Post := fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
    MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
    HeapRwCover sInit.mem sf.mem roots ∧
    (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
    (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req saved sf roots)
  change SepWP _ _ s Pre Post _
  have hSlow : (st.ctx.active[sc]'ha = 0#64 ∨ ∃ g ∈ st.groups,
      g.metaPtr = st.ctx.active[sc]'ha ∧ g.availMask = 0#32) →
      SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
        (saved.readReg64 .lr) s Pre Post (fun _ => ⌜False⌝) := by
    intro hEmpty
    let Frame := MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp
    have hTest := tierCAllocatorVm_malloc_try_slow s sc γ brkStart b st hw hsc ha hEmpty hpc hrun hx22
    apply MultiPlacedLib.seq_codeLoaded (mid := tierCFastPl27.base + 756#64) hcl
    refine SepWP.weaken_pre (by dsimp only [Pre, Frame]; sep_entail)
      (heapVecU8_seq_frame hTest (F := Frame) ?_)
    rintro sr Qr hpcr hrunr ⟨hPres, hQr⟩
    rcases hPres with ⟨hSpR, hBrkR, hMemR, hPhysR, hProcR, hCSR⟩
    apply SepWP.done hpcr hrunr
    intro hclr
    have hConR : physPlusRw sr = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢; rw [hMemR, hPhysR]; exact hconserve
    have hUntouched : MallocImplUntouchedCS saved sr :=
      ⟨hCSR.readReg64_x26.trans hCS.1, hCSR.readReg64_x27.trans hCS.2.1,
        hCSR.readReg64_x28.trans hCS.2.2.1, hCSR.vregs.trans hCS.2.2.2⟩
    have hRun := tierCAllocatorVm_malloc_slow_resources h n sInit saved sr γ tp brkStart b ivs st sc req
      (hBrkR.symm ▸ hw) hi hsc hReq hReqMax hSc2 hSc24 hSc24M htp hbrkStart hpcr hrunr
      (hSpR.trans hsp) hal (MallocngProcPreserved.trans hProc hProcR) hUntouched
      (by rw [hMemR]; exact hPerm) (hCSR.readReg64_x19.trans hx19) (hCSR.readReg64_x20.trans hx20)
      (hCSR.readReg64_x24.trans hx24) (hCSR.readReg64_x25.trans hx25) hclr hf hcost hcount hsum hConR
      (by rw [hMemR]; exact hcover) (by rw [hMemR]; exact hmapped)
    have hRun' := SepWP.of_sameHooks
      (P := tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
      (Q := tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
      (by intro pc; simp only [tierCFastPC27, tierCSlotCallPC27, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclr 27 (by decide)).of_base_code rfl rfl) hRun
    refine SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQr) ?_) hRun'
    dsimp only [Frame]
    rw [hBrkR]
    sep_entail
  by_cases hHead : st.ctx.active[sc]'ha = 0#64
  · exact hSlow (Or.inl hHead)
  · obtain ⟨g, hg, hGsc, hActive⟩ := tierCAllocator_slot_head hw hsc hHead
    have hMetaNe : g.metaPtr ≠ 0#64 := fun hm => hHead ((hActive ha).trans hm)
    by_cases hAv : g.availMask = 0#32
    · exact hSlow (Or.inr ⟨g, hg, (hActive ha).symm, hAv⟩)
    · have hFast := tierCAllocatorVm_malloc_fast_complete_roots (γ := γ) hcl hi hw hReqMax hsc g hg hGsc hMetaNe hAv
        hReq hSc2 hSc24 hSc24M htp hbrkStart hPerm hpc hrun hsp
        (by simpa only [State.spAligned, beq_iff_eq] using hal) hProc hCS hx19 hx20
        (hx22.trans (hActive ha)) hx24 hx25
      refine SepWP.mono hFast ?_ (by wp_close_oom_default)
      rintro sf Qf _ _ ⟨hSpF, hCSF, hProcF, hBrkF, hPermF, hPhysF, hQf⟩
      have hConF : physPlusRw sf = physPlusRw sInit := by
        unfold physPlusRw at hconserve ⊢; rw [hPhysF, rwBytes_congr (congrFun hPermF)]; exact hconserve
      have hReserve := tierCAllocator_current_step_reserve h n sInit s b ivs hf hcost hsum hconserve hcover
      refine ⟨dynamicRootRegions st, hSpF, hCSF, hProcF, hConF, by omega, ?_, ?_, hQf⟩
      · rw [← hi.2.2.1]
        intro a ha; exact hcover a (by rw [← hPermF]; exact ha)
      · rw [← hi.2.2.1]
        intro a ha; exact hmapped a (by rw [← hPermF]; exact ha)


/-- Original interface as a projection of the complete current-resource result. -/
theorem tierCAllocatorVm_malloc_try_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit saved s : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (sc req : Nat)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hSc2 : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req 16)
    (hSc24 : sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (htp : saved.tpidrEl0 = tp) (hbrkStart : saved.brkStart = brkStart)
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (hsp : s.sp = saved.sp - 80#64) (hal : saved.spAligned = true)
    (hProc : MallocngProcPreserved saved s) (hCS : MallocImplUntouchedCS saved s)
    (hPerm : s.mem.perm = saved.mem.perm)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (ha : sc < st.ctx.active.length)
    (hx22 : s.readReg64 .x22 = st.ctx.active[sc]'ha)
    (hx24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s.mem ivs)
    (hmapped : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
      (saved.readReg64 .lr) s
      (MallocImplSavedRegs saved (saved.sp - 80#64) ∗ stackFrameAt (saved.sp - 80#64) 624 ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        MallocngProcPreserved saved sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req saved sf))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_try_resources h n sInit saved s γ tp brkStart b ivs st sc req hw hi hsc hReq hReqMax hSc2 hSc24 hSc24M htp hbrkStart hpc hrun hsp hal hProc hCS hPerm hx19 hx20 ha hx22 hx24 hx25 hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
