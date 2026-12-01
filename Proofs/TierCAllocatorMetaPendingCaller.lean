module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaPendingCall
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCaller

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude

/-- Actual block27 metadata BL with pending user mappings from the real
enclosing prefix kept explicit. The unchanged reviewed resources derive all
local metadata reserves and retain a fullstep through the complete return. -/
theorem tierCAllocatorVm_malloc_meta_pending_call [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit before s0 : State)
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
    (k bound : Nat)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem before.mem ivs)
    (hmapped : ∀ a, (before.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hupgrade : HeapRwUpgrade before.mem s0.mem ivs)
    (hdelta : MallocngMappedDelta k bound before.mem s0.mem)
    (hk : k ≤ 16) (hbound : bound + 8192 ≤ tierCFundingStepReserve h n) :
    let entry := (s0.writeReg64 .lr (tierCMallocMetaPl27.base + 580#64)).setPC tierCMetaExhaustedPl25.base
    SepWP (tierCMallocMetaPC27.rebase tierCMallocMetaPl27.base (fun _ => none)) (tierCMallocMetaPl27.base + 580#64) s0
      (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ ivsf pending : List (BitVec 64 × Nat),
        tierCAllocatorMetaInitializedPost entry inflight γ brkStart b ivs st errno ivsf sf Q ∧
        pending.length ≤ k ∧ (pending.map Prod.snd).sum ≤ bound ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem (ivsf ++ pending) ∧
        (∀ a, (sf.mem.perm a).mapped = true →
          MallocngInIntervals (h.staticIvs ++ (ivsf ++ pending)) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  dsimp only
  let entry := (s0.writeReg64 .lr (tierCMallocMetaPl27.base + 580#64)).setPC tierCMetaExhaustedPl25.base
  have hcall := tierCAllocatorVm_meta_pending_call (tierCMallocMetaPC27.rebase tierCMallocMetaPl27.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit before entry inflight γ brkStart b ivs st errno hw hi hinflight hbrkStart
    rfl (by simpa only [entry, arm64_norm] using hrun) hsp hcl hf hcost hcount hsum
    k bound hconserve hcover hmapped hupgrade hdelta hk hbound
  wp_step
  simpa only [entry, arm64_norm, stackFrame] using hcall

/-- Actual block26 metadata BL with pending user mappings from the real
enclosing prefix kept explicit. The unchanged reviewed resources derive all
local metadata reserves and retain a fullstep through the complete return. -/
theorem tierCAllocatorVm_group_meta_pending_call [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit before s0 : State)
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
    (k bound : Nat)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem before.mem ivs)
    (hmapped : ∀ a, (before.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hupgrade : HeapRwUpgrade before.mem s0.mem ivs)
    (hdelta : MallocngMappedDelta k bound before.mem s0.mem)
    (hk : k ≤ 16) (hbound : bound + 8192 ≤ tierCFundingStepReserve h n) :
    let entry := (s0.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
    SepWP (tierCMallocMetaPC26.rebase tierCMallocMetaPl26.base (fun _ => none)) (tierCMallocMetaPl26.base + 664#64) s0
      (stackFrame s0 144 ∗
      MallocngCoreStInflightA inflight γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => ∃ ivsf pending : List (BitVec 64 × Nat),
        tierCAllocatorMetaInitializedPost entry inflight γ brkStart b ivs st errno ivsf sf Q ∧
        pending.length ≤ k ∧ (pending.map Prod.snd).sum ≤ bound ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem (ivsf ++ pending) ∧
        (∀ a, (sf.mem.perm a).mapped = true →
          MallocngInIntervals (h.staticIvs ++ (ivsf ++ pending)) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail) := by
  dsimp only
  let entry := (s0.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base
  have hcall := tierCAllocatorVm_meta_pending_call (tierCMallocMetaPC26.rebase tierCMallocMetaPl26.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit before entry inflight γ brkStart b ivs st errno hw hi hinflight hbrkStart
    rfl (by simpa only [entry, arm64_norm] using hrun) hsp hcl hf hcost hcount hsum
    k bound hconserve hcover hmapped hupgrade hdelta hk hbound
  wp_step
  simpa only [entry, arm64_norm, stackFrame] using hcall

end CaseStudies.AlloyRlp.Proofs
