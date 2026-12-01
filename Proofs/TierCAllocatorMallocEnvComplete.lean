module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocStockComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Invoke the complete real stock malloc from its actual concrete caller
environment. Full WF, CountIvs, process fields, concrete model and initial
byte bound are recovered from owned resources, with no extra model premise.
This internal caller-resource theorem uses no allocator assumption. -/
theorem tierCAllocatorVm_malloc_env_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hpc : s0.pc = tierCStockMallocPl22.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗ stackFrame s0 704)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req s0 sf roots))
      (fun _ => ⌜False⌝) := by
  simp only [MallocngEnv, mallocngIface]
  rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc]
  apply SepWP.exists_elim
  intro st
  apply SepWP.pure_elim
  rintro ⟨htp, hbrkStart⟩
  apply SepWP.weaken_pre (P' := ⌜MallocngCountIvsWF b ivs st⌝ ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗
    MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
    MallocngRuntime tierCEnframeStoreAddrs tp ∗ stackFrame s0 704) (by sep_entail)
  apply SepWP.pure_elim
  intro hi
  let Rest := MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
    (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗
    (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗ ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗
    MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MappedSet st.masterDom (OwnedMappedByte st)
  have hCore : MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st =
      ⌜MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st⌝ ∗ Rest := rfl
  rw [hCore]
  simp only [sepConj_assoc]
  apply SepWP.weaken_pre (P' :=
    ⌜MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st⌝ ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗ Rest ∗
    MallocngRuntime tierCEnframeStoreAddrs tp ∗ stackFrame s0 704) (by sep_entail)
  apply SepWP.pure_elim
  intro hw
  have hBytes : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n := by
    rw [hi.2.2.1]
    exact tierCSmallClaims_profile_bytes h n hw hi (by decide) (tierCSmallClaims_initial hw) hcost hcount
  have hRun := tierCAllocatorVm_malloc_stock_resources h n sInit s0 γ tp brkStart b ivs st req
    hreq hx0 hw hi htp hbrkStart hpc hrun hal hcl hf hcost hcount hBytes hconserve hcover hmapped
  refine SepWP.weaken_pre ?_ hRun
  rw [hCore]
  rw [propext ⟨fun _ => trivial, fun _ => hw⟩, pure_true, emp_sepConj]
  dsimp only [Rest]
  sep_entail


/-- Original interface as a projection of the complete current-resource result. -/
theorem tierCAllocatorVm_malloc_env_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hpc : s0.pc = tierCStockMallocPl22.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗ stackFrame s0 704)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req s0 sf))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_env_resources h n sInit s0 γ tp brkStart b ivs req hreq hx0 hpc hrun hal hcl hf hcost hcount hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
