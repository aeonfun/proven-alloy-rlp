module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Real malloc from its original entry for every request in the unchanged
reviewed caller envelope: both complete small/medium recursion and large
mmap/metadata branches, token transfer, all saved registers and full RET.
The envelope and current resources are internal caller obligations, not new
public premises or allocator assumptions. -/
theorem tierCAllocatorVm_malloc_resources [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMallocEntryPl27.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCMallocEntryPC27.rebase tierCMallocEntryPl27.base (fun _ => none))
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
  by_cases hSmall : req ≤ 131051
  · have hs := tierCAllocatorVm_malloc_small_resources h n sInit s0 γ tp brkStart b ivs st req
      hSmall hx0 hw hi htp hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped
    exact SepWP.of_sameHooks
      (P := tierCMallocEntryPC27.rebase tierCMallocEntryPl27.base (fun _ => none))
      (Q := tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none))
      (by intro pc; simp only [tierCMallocEntryPC27, tierCSmallPC27, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hcl 27 (by decide)).of_base_code rfl rfl) hs
  · have hMax : req ≤ MallocngMaxAllocSize := Nat.le_trans hreq hf.1
    have hEntry := tierCAllocatorVm_malloc_large_entry s0 req (by omega) hMax hx0 hpc hrun hal
    apply MultiPlacedLib.seq_codeLoaded (mid := tierCMallocEntryPl27.base + 480#64) hcl
    refine SepWP.weaken_pre (by sep_entail)
      (heapVecU8_seq_frame hEntry
        (F := MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp) ?_)
    rintro sm Qm hpcm hrunm ⟨hSpM, hBrkM, hPermM, hPhysM, hProcM, hCSM, h20M, hQm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hwM : MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart sm.brk b.liveCost b.peakCost st :=
      hBrkM.symm ▸ hw
    have hConM : physPlusRw sm = physPlusRw sInit := by
      unfold physPlusRw at hconserve ⊢
      rw [hPhysM, rwBytes_congr (congrFun hPermM)]; exact hconserve
    have hCovM : HeapRwCover sInit.mem sm.mem ivs := by
      intro a ha; exact hcover a (by rw [← hPermM]; exact ha)
    have hMapM : ∀ a, (sm.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
      intro a ha; exact hmapped a (by rw [← hPermM]; exact ha)
    have hAlM : sm.spAligned = true := by
      simpa only [State.spAligned, hSpM] using sp_sub_80_aligned
        (by simpa only [State.spAligned, beq_iff_eq] using hal)
    have hLarge := tierCAllocatorVm_malloc_large_resources h n sInit s0 sm γ tp brkStart b ivs st req
      (by omega) hreq h20M hwM hi htp hbrkStart hSpM hal hProcM hCSM hPermM hpcm hrunm hAlM
      hclm hf hcost hcount hsum hConM hCovM hMapM
    have hLarge' := SepWP.of_sameHooks
      (P := tierCMallocEntryPC27.rebase tierCMallocEntryPl27.base (fun _ => none))
      (Q := tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (by intro pc; simp only [tierCMallocEntryPC27, tierCLargePC27, PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclm 27 (by decide)).of_base_code rfl rfl) hLarge
    refine SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQm) ?_) (SepWP.mono hLarge' ?_)
    · rw [hBrkM]
      simp only [MallocngCoreStA]
      sep_entail
    · rintro sf Qf _ _ ⟨roots, hSpF, hCSF, hProcF, hConF, hUpF, hReserveF, hCovF, hMapF, hQf⟩
      exact ⟨roots, hSpF, hCSF, hProcF, hConF, hReserveF, hCovF, hMapF, hQf⟩


/-- Original interface as a projection of the complete current-resource result. -/
theorem tierCAllocatorVm_malloc_complete [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (req : Nat)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMallocEntryPl27.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCMallocEntryPC27.rebase tierCMallocEntryPl27.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 704 ∗ MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req s0 sf))
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_resources h n sInit s0 γ tp brkStart b ivs st req hreq hx0 hw hi htp hbrkStart hpc hrun hal hcl hf hcost hcount hsum hconserve hcover hmapped) ?_
  rintro sf Q _ _ ⟨roots, hSp, hCS, hProc, hCon, hReserve, hCov, hMap, hQ⟩
  exact ⟨hSp, hCS, hProc, hCon, hReserve, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
