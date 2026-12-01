module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCMallocMetaMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMallocMeta 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [576 → 576]
gen_block_fetches tierCMallocMeta 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [660 → 660]

@[simp, arm64_norm, wp_norm] theorem tierCMallocMeta_target27 [RlpTierCHeapPlaced] :
    tierCMallocMetaPl27.base + 576#64 + (tierCMallocMetaPl27.ρ "__malloc_alloc_meta" - tierCMallocMetaPl27.base - 576#64) =
      tierCMetaExhaustedPl25.base := by
  have hl : lookupBlockSym "__malloc_alloc_meta" alloyRlpTierCHeapMultiLib.blocks = some (25, 0) := by decide
  have he : tierCMallocMetaPl27.ρ "__malloc_alloc_meta" = tierCMetaExhaustedPl25.base := by
    simp [tierCMallocMetaPl27, tierCMetaExhaustedPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- Actual block27 metadata BL through every real metadata path and back
to its original continuation. Includes the BL's real LR write; all concrete
caller resources, exact current coverage and remaining step reserve survive. -/
theorem tierCAllocatorVm_malloc_meta_call [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMallocMetaPl27.base + 576#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let entry := (s0.writeReg64 .lr (tierCMallocMetaPl27.base + 580#64)).setPC tierCMetaExhaustedPl25.base
    SepWP (tierCMallocMetaPC27.rebase tierCMallocMetaPl27.base (fun _ => none)) (tierCMallocMetaPl27.base + 580#64) s0
      (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ ivsf,
        tierCAllocatorMetaInitializedPost entry inflight γ brkStart b ivs st errno ivsf sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  dsimp only
  let entry := (s0.writeReg64 .lr (tierCMallocMetaPl27.base + 580#64)).setPC tierCMetaExhaustedPl25.base
  have hcall := tierCAllocatorVm_meta_call (tierCMallocMetaPC27.rebase tierCMallocMetaPl27.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit entry inflight γ brkStart b ivs st errno hw hi hinflight hbrkStart
    rfl (by simpa only [entry, arm64_norm] using hrun) hsp hcl hf hcost hcount hsum
    hconserve hcover hmapped
  wp_step
  simpa only [entry, arm64_norm, stackFrame] using hcall

@[simp, arm64_norm, wp_norm] theorem tierCMallocMeta_target26 [RlpTierCHeapPlaced] :
    tierCMallocMetaPl26.base + 660#64 + (tierCMallocMetaPl26.ρ "__malloc_alloc_meta" - tierCMallocMetaPl26.base - 660#64) =
      tierCMetaExhaustedPl25.base := by
  have hl : lookupBlockSym "__malloc_alloc_meta" alloyRlpTierCHeapMultiLib.blocks = some (25, 0) := by decide
  have he : tierCMallocMetaPl26.ρ "__malloc_alloc_meta" = tierCMetaExhaustedPl25.base := by
    simp [tierCMallocMetaPl26, tierCMetaExhaustedPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- Actual block26 metadata BL through every real metadata path and back
to its original continuation. Includes the BL's real LR write; all concrete
caller resources, exact current coverage and remaining step reserve survive. -/
theorem tierCAllocatorVm_group_meta_call [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMallocMetaPl26.base + 660#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let entry := (s0.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
    SepWP (tierCMallocMetaPC26.rebase tierCMallocMetaPl26.base (fun _ => none)) (tierCMallocMetaPl26.base + 664#64) s0
      (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ ivsf,
        tierCAllocatorMetaInitializedPost entry inflight γ brkStart b ivs st errno ivsf sf Q ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  dsimp only
  let entry := (s0.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
  have hcall := tierCAllocatorVm_meta_call (tierCMallocMetaPC26.rebase tierCMallocMetaPl26.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit entry inflight γ brkStart b ivs st errno hw hi hinflight hbrkStart
    rfl (by simpa only [entry, arm64_norm] using hrun) hsp hcl hf hcost hcount hsum
    hconserve hcover hmapped
  wp_step
  simpa only [entry, arm64_norm, stackFrame] using hcall

end CaseStudies.AlloyRlp.Proofs
