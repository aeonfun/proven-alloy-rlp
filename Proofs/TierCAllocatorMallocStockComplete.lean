module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCStockMallocMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCStockMalloc 22 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 1 rebase rho sub [0 → 0]

@[simp, arm64_norm, wp_norm] theorem tierCStockMalloc_target [RlpTierCHeapPlaced] :
    tierCStockMallocPl22.base +
      (tierCStockMallocPl22.ρ "__libc_malloc_impl" - tierCStockMallocPl22.base) = nestedMpl.base 27 := by
  have hl : lookupBlockSym "__libc_malloc_impl" alloyRlpTierCHeapMultiLib.blocks = some (27, 0) := by decide
  have he : tierCStockMallocPl22.ρ "__libc_malloc_impl" = nestedMpl.base 27 := by
    simp [tierCStockMallocPl22, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_omega

/-- Actual stock malloc tail jump, preserving the exact whole machine state
apart from its program counter. -/
theorem tierCAllocatorVm_malloc_stock_entry [RlpTierCHeapPlaced]
    (s : State) (hpc : s.pc = tierCStockMallocPl22.base) (hrun : s.status = .Running) :
    SepWP (tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
      (nestedMpl.base 27) s emp
      (sepPost (fun sf => sf = s.setPC (nestedMpl.base 27)) emp) := by
  have hpc0 : s.pc = tierCStockMallocPl22.base + 0#64 := by simpa only [BitVec.add_zero] using hpc
  wp_step
  apply SepWP.done
  · rfl
  · exact hrun
  · exact ⟨rfl, Entails.refl _⟩

/-- Complete stock malloc at the exact real entry used by vector callers.
Every request admitted by the unchanged reviewed resource envelope executes
the actual wrapper, implementation, recursion, token transfer and full RET. -/
theorem tierCAllocatorVm_malloc_stock_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCStockMallocPl22.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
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
  have he := tierCAllocatorVm_malloc_stock_entry s0 hpc hrun
  refine SepWP.bind_sepPost he (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  subst sm
  have hClImpl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl (s0.setPC (nestedMpl.base 27)).mem := hcl
  have hiM := tierCAllocatorVm_malloc_resources h n sInit (s0.setPC (nestedMpl.base 27)) γ tp brkStart b ivs st req
    hreq hx0 hw hi htp hbrkStart hpcm hrunm hal hClImpl hf hcost hcount hsum hconserve hcover hmapped
  have hiM' := SepWP.of_sameHooks
    (P := tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
    (Q := tierCMallocEntryPC27.rebase tierCMallocEntryPl27.base (fun _ => none))
    (by intro pc; simp only [tierCStockMallocPC22, tierCMallocEntryPC27, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hClImpl 27 (by decide)).of_base_code rfl rfl) hiM
  exact SepWP.weaken_pre (by simp only [emp_sepConj]; exact Entails.refl _) hiM'


/-- Original interface as a projection of the complete current-resource result. -/
theorem tierCAllocatorVm_malloc_stock_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCStockMallocPl22.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCStockMallocPC22.rebase tierCStockMallocPl22.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 704 ∗ MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req s0 sf))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_stock_resources h n sInit s0 γ tp brkStart b ivs st req hreq hx0 hw hi htp hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
