module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocTryComplete
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Entire original small/medium malloc entry: real prologue and class
selection, every coarse-class decision, available and fallback head tests,
all recursive slot bodies, enframe/token transfer and full ABI/RET.
The actual reviewed resource bounds fund every local allocation. -/
theorem tierCAllocatorVm_malloc_small_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (req : Nat)
    (hreq : req ≤ 131051) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCSmallPl27.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 704 ∗ MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req s0 sf roots))
      (fun _ => ⌜False⌝) := by
  let sc0 := sizeToClassUnits ((req + 3) / 16)
  have hsc0 := (sizeToClass_spec hreq).1
  have hMax : req ≤ MallocngMaxAllocSize := by rw [mallocngMaxAllocSize_eq]; omega
  have hPrep := tierCAllocatorVm_malloc_small_prepare s0 tp req hreq hx0 hpc hrun hal
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCSmallPl27.base + 220#64) hcl
  refine SepWP.weaken_pre (by sep_entail)
    (heapVecU8_seq_frame hPrep
      (F := MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st) ?_)
  rintro sm Qm hpcm hrunm ⟨hSpM, hBrkM, hPermM, hPhysM, hProcM, hCSM, h19M, h20M, h21M, h24M, hQm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hwM : MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart sm.brk b.liveCost b.peakCost st :=
    hBrkM.symm ▸ hw
  let Frame := ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗
    MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp
  let Post := fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
    MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
    HeapRwCover sInit.mem sf.mem roots ∧
    (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
    (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req s0 sf roots)
  have hTail : ∀ (sc : Nat) (s : State) (Q : SepProp),
      (sc = sc0 ∨ (4 ≤ sc0 ∧ sc0 ≤ 31 ∧ sc0 ≠ 6 ∧ sc0 % 2 = 0 ∧ sc = sc0 + 1)) →
      (s.pc = tierCCoarsePl27.base + 336#64 ∧
        ∃ ha : sc < st.ctx.active.length, s.readReg64 .x22 = st.ctx.active[sc]'ha) ∨
        s.pc = tierCCoarsePl27.base + 756#64 →
      s.status = .Running → s.sp = s0.sp - 80#64 → s.brk = sm.brk →
      s.mem = sm.mem → s.physMemAvail = sm.physMemAvail →
      MallocngProcPreserved s0 s → MallocImplUntouchedCS s0 s →
      s.readReg64 .x19 = BitVec.ofNat 64 sc → s.readReg64 .x20 = BitVec.ofNat 64 req →
      s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock →
      s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx →
      (Q ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Frame) →
      SepWP (tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none)) (s0.readReg64 .lr) s Q Post
        (fun _ => ⌜False⌝) := by
    intro sc s Q hChoice hPC hRun hSp hBrk hMem hPhys hProc hCS h19 h20 h24 h25 hQ
    obtain ⟨hsc, hFit, hSc2, hSc24, hSc24M⟩ := coarseBump_sc_props hreq hChoice
    have hwS : MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st :=
      hBrk.symm ▸ hwM
    have hPerm : s.mem.perm = s0.mem.perm := (congrArg Memory.perm hMem).trans hPermM
    have hCon : physPlusRw s = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢
      rw [hMem, hPhys, hPhysM, rwBytes_congr (congrFun hPermM)]
      exact hconserve
    have hCov : HeapRwCover sInit.mem s.mem ivs := by
      intro a ha; exact hcover a (by rw [← hPerm]; exact ha)
    have hMap : ∀ a, (s.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
      intro a ha; exact hmapped a (by rw [← hPerm]; exact ha)
    have hCls : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem := by rw [hMem]; exact hclm
    have hPre : Q ⊢ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp := by
      apply Entails.trans hQ
      simp only [MallocngCoreStA]
      rw [coreSt_eq_parts hwS]
      dsimp only [Frame]
      sep_entail
    apply SepWP.weaken_pre hPre
    rcases hPC with ⟨hpcT, ha, h22⟩ | hpcS
    · have ht := tierCAllocatorVm_malloc_try_resources h n sInit s0 s γ tp brkStart b ivs st sc req
        hwS hi hsc hFit hMax hSc2 hSc24 hSc24M htp hbrkStart hpcT hRun hSp hal hProc hCS
        hPerm h19 h20 ha h22 h24 h25 hCls hf hcost hcount hsum hCon hCov hMap
      exact SepWP.of_sameHooks
        (P := tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none))
        (Q := tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
        (by intro pc; simp only [tierCCoarsePC27, tierCFastPC27, PlacedLib.externAt?_program_rebase_none]) rfl
        ((hCls 27 (by decide)).of_base_code rfl rfl) ht
    · have ht := tierCAllocatorVm_malloc_slow_resources h n sInit s0 s γ tp brkStart b ivs st sc req
        hwS hi hsc hFit hMax hSc2 hSc24 hSc24M htp hbrkStart hpcS hRun hSp hal hProc hCS
        hPerm h19 h20 h24 h25 hCls hf hcost hcount hsum hCon hCov hMap
      exact SepWP.of_sameHooks
        (P := tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none))
        (Q := tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
        (by intro pc; simp only [tierCCoarsePC27, tierCSlotCallPC27, PlacedLib.externAt?_program_rebase_none]) rfl
        ((hCls 27 (by decide)).of_base_code rfl rfl) ht
  have hCoarse := tierCAllocatorVm_malloc_coarse (F := Frame) (post := Post) (oom := fun _ => ⌜False⌝)
    hwM hsc0 hpcm hrunm hSpM hProcM hCSM h19M h20M h21M h24M
    (fun sc s Q hc hsc ha hp hr hs hb hm hf hproc hcs h19 h20 h22 h24 h25 he =>
      hTail sc s Q hc (Or.inl ⟨hp, ha, h22⟩) hr hs hb hm hf hproc hcs h19 h20 h24 h25 he)
    (fun sc s Q hc hsc hp hr hs hb hm hf hproc hcs h19 h20 h24 h25 he =>
      hTail sc s Q hc (Or.inr hp) hr hs hb hm hf hproc hcs h19 h20 h24 h25 he)
  have hCoarse' := SepWP.of_sameHooks
    (P := tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none))
    (Q := tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none))
    (by intro pc; simp only [tierCSmallPC27, tierCCoarsePC27, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 27 (by decide)).of_base_code rfl rfl) hCoarse
  apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQm) ?_) hCoarse'
  rw [show s0.brk = sm.brk from hBrkM.symm]
  simp only [MallocngCoreStA]
  rw [coreSt_eq_parts hwM]
  dsimp only [Frame]
  sep_entail


/-- Original interface as a projection of the complete current-resource result. -/
theorem tierCAllocatorVm_malloc_small_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (req : Nat)
    (hreq : req ≤ 131051) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCSmallPl27.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 704 ∗ MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req s0 sf))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_small_resources h n sInit s0 γ tp brkStart b ivs st req hreq hx0 hw hi htp hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
