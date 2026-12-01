module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorModelCover

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The exact returned wrapper post establishes the physical invariant and
its permission obligation directly from the current concrete model. -/
theorem tierCAllocatorModel_available_post_accounting {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hn : st.ctx.availMetaAreaCount ≠ 0#64)
    (mpl : MultiPlacement) (s0 sf : State) :
    (tierCAllocatorVmMprotectSpec mpl st.ctx.availMetaAreas
      (List.replicate 4096 0#8) 4096).post () s0 sf ⊢
      ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗
      (tierCAllocatorVmMprotectSpec mpl st.ctx.availMetaAreas
        (List.replicate 4096 0#8) 4096).post () s0 sf := by
  simp only [tierCAllocatorVmMprotectSpec]
  apply Entails.pure_left
  intro hp
  have hperm := hp.2.2.2.2.1
  have hphys := hp.2.2.2.2.2.2
  exact Entails.pure_right
    ⟨hphys, tierCAllocatorModel_available_upgrade hw hi hn hperm⟩
    (Entails.pure_right hp (Entails.refl _))

/-- The actual metadata-body promotion from its current concrete core.
The protected page, its alignment and zero bytes, and the current dynamic
interval cover all follow from WF. Every other core resource is framed
through the real BL/SVC/wrapper RET; terminal OOM remains the actual outcome.
This is an internal machine-call lemma and assumes no allocator theorem. -/
theorem tierCAllocatorVm_meta_model_promote [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk
      b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hn : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCVmPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx21 : s0.readReg64 .x21 = st.ctx.availMetaAreas)
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
      (tierCVmPl25.base + 564#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗
          (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
            (List.replicate 4096 0#8) 4096).post () s0 sf ∗
          tierCAllocatorCoreWithoutPage inflight γ A brkStart s0.brk
            b.liveCost b.peakCost st st.ctx.availMetaAreas))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
        (List.replicate 4096 0#8) 4096).onOom () s0 sf) := by
  dsimp only
  have hp := tierCAllocatorModel_available_page hw hn
  have hcall := tierCAllocatorVm_meta_mprotect_return s0 st.ctx.availMetaAreas
    (List.replicate 4096 0#8) (by simp) hpc hrun hsp hcl hx21 hx24 hp.2.2.1 hp.2.2.2.1
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk b.liveCost b.peakCost st := hw
  have hf := heapVecU8_frame hcall
    (F := tierCAllocatorCoreWithoutPage inflight γ A brkStart s0.brk
      b.liveCost b.peakCost st st.ctx.availMetaAreas)
  refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_)
  · rw [tierCAllocatorModel_extract_available_page hwA hn]
    sep_entail
  · intro sf Q hpcf hrunf hpost
    obtain ⟨Qc, ⟨hspf, hcsf, hent⟩, hframe⟩ := hpost
    refine ⟨hspf, hcsf, Entails.trans hframe ?_⟩
    have he := Entails.trans hent
      (tierCAllocatorModel_available_post_accounting hw hi hn nestedMpl s0 sf)
    exact Entails.trans (sepConj_mono_left he) (Entails.of_eq (by rw [sepConj_assoc]))

/-- Local physical room eliminates the genuine OOM alternative of this
concrete-core call. It is an internal bound to be derived from the original
reviewed reserve during whole-call composition. -/
theorem tierCAllocatorVm_meta_model_promote_total [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk
      b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hn : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCVmPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx21 : s0.readReg64 .x21 = st.ctx.availMetaAreas)
    (hx24 : s0.readReg64 .x24 = 4096#64) (hreserve : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
      (tierCVmPl25.base + 564#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗
          (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
            (List.replicate 4096 0#8) 4096).post () s0 sf ∗
          tierCAllocatorCoreWithoutPage inflight γ A brkStart s0.brk
            b.liveCost b.peakCost st st.ctx.availMetaAreas)) := by
  exact tierCAllocatorVm_mprotect_total nestedMpl st.ctx.availMetaAreas
    (List.replicate 4096 0#8) 4096 s0 hreserve
    (tierCAllocatorVm_meta_model_promote s0 inflight γ brkStart b ivs st hw hi hn
      hpc hrun hsp hcl hx21 hx24)

end CaseStudies.AlloyRlp.Proofs
