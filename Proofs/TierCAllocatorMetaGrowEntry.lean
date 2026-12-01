module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaCoreGrowth

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact original-entry facts at the reached stock metadata growth setup. -/
def tierCAllocatorMetaGrowthEntryState [RlpTierCHeapPlaced] (s0 sm : State) : Prop :=
  sm.pc = tierCMetaExhaustedPl25.base + 284#64 ∧ sm.status = .Running ∧
  sm.brk = s0.brk ∧ sm.sp = s0.sp - 80#64 ∧
  sm.physMemAvail = s0.physMemAvail ∧ sm.mem.perm = s0.mem.perm ∧
  MallocngProcPreserved s0 sm ∧
  sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
  sm.readReg64 .x21 = s0.brk ∧ sm.readReg64 .x22 = s0.brk + 4096#64 ∧
  sm.readReg64 .x24 = 4096#64 ∧
  CalleeSavedPreserved (tierCAllocatorMetaRestored sm s0) s0

/-- Terminal growth OOM relative to original entry; stack saves may have
changed bytes, while permissions/physical/process state are exactly retained. -/
def tierCAllocatorMetaGrowthEntryOom (s0 sf : State) : SepProp :=
  ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
    sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
    sf.physMemAvail < 4096 ∧ physPlusRw sf = physPlusRw s0⌝

/-- Original initialized exhausted entry through the actual growth SVC.
The precise reached-call Steps witness, full core, original saved frame and
all remaining scratch are retained. Success supplies real kernel guards and
current-root disjointness; recoverable rejection and genuine OOM are covered. -/
theorem tierCAllocatorVm_meta_grow_from_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ BitVec.allOnes 64)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 296#64) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => ∃ (sm : State) (Qcall : SepProp),
        Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sm ∧
        tierCAllocatorMetaGrowthEntryState s0 sm ∧
        tierCAllocatorMetaCoreGrowthPost sm inflight γ brkStart liveCost peakCost st sf Qcall ∧
        (Q ⊢ Qcall ∗ tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
          stackFrameAt (s0.sp - 80#64) 48 ∗ memRegion (s0.sp - 16#64) 16 ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (tierCAllocatorMetaGrowthEntryOom s0) := by
  dsimp only
  have hmode := hw.brk_mode_wf.1 ⟨hinit, hneg⟩
  have hentry := heapVecU8_with_steps
    (tierCAllocatorVm_meta_exhausted_entry s0 inflight γ brkStart liveCost peakCost st
      hw hinit hfree hbump hmode.2.2.1 hpc hrun hsp hcl)
  simp only [hneg, ↓reduceIte] at hentry
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaExhaustedPl25.base + 284#64) hcl
  refine SepWP.seq (SepWP.mono hentry (fun _ _ _ _ hp => hp)
    (by wp_close_oom_default)) ?_
  intro sm Q hpcm hrunm ⟨hsteps, ⟨hpure, he⟩⟩
  rcases hpure with ⟨h19m, h20m, h1m, h21m, h24m, h22m, hspm, hspam,
    hcsm, hprocm, hpermm, hphysm, hbrkm⟩
  have hx22 : sm.readReg64 .x22 = sm.brk + 4096#64 := by
    simpa only [hneg, ↓reduceIte, hmode.1, ← hbrkm] using h22m
  have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk liveCost peakCost st := by
    rwa [hbrkm]
  apply SepWP.weaken_pre he
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcall := SepWP.of_sameHooks
    (P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
    (Q := tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaExhaustedPC25, tierCMetaGrowPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_core_grow sm inflight γ brkStart liveCost peakCost st hwM
      (hprocm.2.2.2.1.trans hbrkStart) hpcm hrunm hx22)
  have hf := heapVecU8_frame hcall (F := tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
    stackFrameAt (s0.sp - 80#64) 48 ∗ memRegion (s0.sp - 16#64) 16 ∗
    ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
  refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ ?_)
  · rw [hbrkm]
    sep_entail
  · intro sf Qf _ _ ⟨Qr, hp, her⟩
    refine ⟨sm, Qr, hsteps, ?_, hp, her⟩
    exact ⟨hpcm, hrunm, hbrkm, hspm, hphysm, hpermm, hprocm, h20m,
      h21m.trans hmode.1, by simpa only [hbrkm] using hx22, h24m, hcsm⟩
  · intro sf R hstatus hm
    simp only [tierCAllocatorVmMetaGrowthOom, tierCAllocatorMetaGrowthEntryOom,
      satisfies_pure_sepConj] at hm ⊢
    rcases hm.1 with ⟨hmem, hphy, hfs, htr, hsig, hshort, hconserve⟩
    have hnewNat : (sm.brk + 4096#64).toNat = sm.brk.toNat + 4096 := by
      have hb := hwM.brk_bounds
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hshort' : sf.physMemAvail < 4096 := by rw [hnewNat] at hshort; omega
    have hconserve' : physPlusRw sm = physPlusRw s0 := by
      unfold physPlusRw
      rw [hphysm, rwBytes_congr (congrFun hpermm)]
    exact ⟨⟨(congrArg Memory.perm hmem).trans hpermm, hphy.trans hphysm,
      hfs.trans hprocm.1, htr.trans hprocm.2.1, hsig.trans hprocm.2.2.2.2.2.2,
      hshort', hconserve.trans hconserve'⟩, hm.2⟩

/-- The original-entry growth path returns its real success or rejection
under a current physical page reserve. Only the genuine terminal OOM is
excluded, without a syscall-success or virtual-gap premise. -/
theorem tierCAllocatorVm_meta_grow_from_entry_total [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ BitVec.allOnes 64)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hreserve : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 296#64) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => ∃ (sm : State) (Qcall : SepProp),
        Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sm ∧
        tierCAllocatorMetaGrowthEntryState s0 sm ∧
        tierCAllocatorMetaCoreGrowthPost sm inflight γ brkStart liveCost peakCost st sf Qcall ∧
        (Q ⊢ Qcall ∗ tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
          stackFrameAt (s0.sp - 80#64) 48 ∗ memRegion (s0.sp - 16#64) 16 ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  refine tierCAllocatorVm_without_oom
    (tierCAllocatorVm_meta_grow_from_entry s0 inflight γ brkStart liveCost peakCost st
      hw hbrkStart hinit hfree hbump hneg hpc hrun hsp hcl) ?_
  intro sf R hm
  simp only [tierCAllocatorMetaGrowthEntryOom, satisfies_pure_sepConj] at hm
  obtain ⟨_, hp, _, _, _, hshort, _⟩ := hm.1
  omega

end CaseStudies.AlloyRlp.Proofs
