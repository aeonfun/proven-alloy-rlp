module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original-entry facts at the actual lazy brk query. -/
def tierCAllocatorMetaLazyQueryState [RlpTierCHeapPlaced] (s0 sm : State) : Prop :=
  sm.pc = tierCMetaExhaustedPl25.base + 424#64 ∧ sm.status = .Running ∧
  sm.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
  sm.readReg64 .x19 = 0#64 ∧ sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
  sm.readReg64 .x21 = 0#64 ∧ sm.readReg64 .x24 = 4096#64 ∧
  sm.sp = s0.sp - 80#64 ∧ sm.spAligned = true ∧
  CalleeSavedPreserved (tierCAllocatorMetaRestored sm s0) s0 ∧
  MallocngProcPreserved s0 sm ∧ sm.mem.perm = s0.mem.perm ∧
  sm.physMemAvail = s0.physMemAvail ∧ sm.brk = s0.brk

/-- Exact original-entry result of lazy setup and the actual second growth
SVC. The reached query/SVC witnesses and all saved original resources survive. -/
def tierCAllocatorMetaLazyGrowEntryPost [RlpTierCHeapPlaced]
    (s0 : State) (γ : GhostName) (st : MallocngSt) (sf : State) (Q : SepProp) : Prop :=
  ∃ (sm : State) (secret : BitVec 64) (Qr : SepProp),
    Steps (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none)) s0 sm ∧
    tierCAllocatorMetaLazyQueryState s0 sm ∧
    tierCAllocatorMetaLazyCorePost sm γ st secret sf Qr ∧
    (Q ⊢ Qr ∗ tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
      stackFrameAt (s0.sp - 80#64) 64 ∗ memRegion (s0.sp - 16#64) 16 ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))

/-- Genuine lazy-growth physical exhaustion, relative to original entry. -/
def tierCAllocatorMetaLazyGrowEntryOom (s0 sf : State) : SepProp :=
  ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
    sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
    sf.physMemAvail < 8192 ∧ physPlusRw sf = physPlusRw s0⌝

/-- Original zero-init metadata entry through the complete actual secret
initializer, real brk query/context store and growing SVC. No independent
snapshot, initialized transient WF, fit/success or allocator premise is used.
The success result retains actual mapping reservations for guard decommit;
ordinary kernel rejection and genuine physical OOM remain covered. -/
theorem tierCAllocatorVm_meta_lazy_grow_from_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart) (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 468#64) s0
      (stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (tierCAllocatorMetaLazyGrowEntryPost s0 γ st)
      (tierCAllocatorMetaLazyGrowEntryOom s0) := by
  dsimp only
  have hentry := heapVecU8_with_steps (tierCAllocatorVm_meta_lazy_from_entry s0 inflight γ
    brkStart liveCost peakCost st hw hinit hpc hrun hsp hcl)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaExhaustedPl25.base + 424#64) hcl
  refine SepWP.seq (SepWP.mono hentry (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_
  intro sm Q hpcm hrunm ⟨hsteps, hp⟩
  rcases hp with ⟨h1m, h19m, h20m, h21m, h24m, hspm, hspam, hcsm, hprocm,
    hpermm, hphysm, hbrkm, secret, he⟩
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
    (tierCAllocatorVm_meta_lazy_core sm inflight γ brkStart liveCost peakCost st secret hwM
      (hprocm.2.2.2.1.trans hbrkStart) hpcm hrunm hclm h1m h24m)
  have hf := heapVecU8_frame hcall (F := tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
    stackFrameAt (s0.sp - 80#64) 64 ∗ memRegion (s0.sp - 16#64) 16 ∗
    ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
  refine SepWP.mono hf ?_ ?_
  · intro sf Qf _ _ ⟨Qr, hret, heframe⟩
    exact ⟨sm, secret, Qr, hsteps,
      ⟨hpcm, hrunm, h1m, h19m, h20m, h21m, h24m, hspm, hspam, hcsm,
        hprocm, hpermm, hphysm, hbrkm⟩, hret, heframe⟩
  · intro sf R hstatus hm
    simp only [tierCAllocatorMetaLazyGrowEntryOom, satisfies_pure_sepConj] at hm ⊢
    rcases hm.1 with ⟨hp, hf, hfs, htr, hsig, hshort⟩
    have hperm := hp.trans hpermm
    have hphys := hf.trans hphysm
    exact ⟨⟨hperm, hphys, hfs.trans hprocm.1, htr.trans hprocm.2.1,
      hsig.trans hprocm.2.2.2.2.2.2, hshort, by
        unfold physPlusRw
        rw [hphys, rwBytes_congr (congrFun hperm)]⟩, hm.2⟩

/-- A local two-page reserve excludes only the actual physical OOM outcome.
This obligation is derived from original reviewed resources by enclosing calls. -/
theorem tierCAllocatorVm_meta_lazy_grow_from_entry_total [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart) (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hreserve : 8192 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 468#64) s0
      (stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (tierCAllocatorMetaLazyGrowEntryPost s0 γ st) := by
  refine tierCAllocatorVm_without_oom
    (tierCAllocatorVm_meta_lazy_grow_from_entry s0 inflight γ brkStart liveCost peakCost st
      hw hbrkStart hinit hpc hrun hsp hcl) ?_
  intro sf R hm
  simp only [tierCAllocatorMetaLazyGrowEntryOom, satisfies_pure_sepConj] at hm
  obtain ⟨_, hp, _, _, _, hshort, _⟩ := hm.1
  omega

end CaseStudies.AlloyRlp.Proofs
