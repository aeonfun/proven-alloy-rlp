module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotExistingReturn

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual drained-head dispatch to another reusable group: freed rotation,
including self rotation, or a fully-drained multi-group dequeue. Both neighbor
alias cases retain the entire concrete heap and exact physical/permission state. -/
theorem tierCAllocatorVm_slot_reuse_dispatch [RlpTierCHeapPlaced]
    (inflight sc : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hAv0 : g.availMask = 0#32)
    (hReuse : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr)
    (hHead : ∀ hAct : sc < st.ctx.active.length, st.ctx.active[sc]'hAct = g.metaPtr)
    (hpc : s.pc = tierCSlotSingletonPl26.base + 68#64) (hrun : s.status = .Running)
    (h1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (h2 : s.readReg64 .x2 = g.metaPtr) (h3 : s.readReg64 .x3 = tierCEnframeStoreAddrs.ctx)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotSingletonPC26.rebase tierCSlotSingletonPl26.base (fun _ => none))
      (tierCSlotSingletonPl26.base + 168#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
        sf.sp = s.sp ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
        g1.sc = sc ∧ g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32 ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = g1.metaPtr) ∧
        sf.readReg64 .x2 = g1.metaPtr ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  by_cases hFr0 : g.freedMask = 0#32
  · have hNxNe : g.next ≠ g.metaPtr := hReuse.resolve_left (fun h => h hFr0)
    refine SepWP.mono (tierCAllocatorVm_slot_dequeue_multi inflight sc γ brkStart liveCost peakCost st g s F
      hwf hg hsc hGsc hAv0 hFr0 hNxNe hHead hpc hrun h1 h2 h3 h22 h23) ?_
    rintro sf Q _ _ ⟨st1, g1, hg1, hsp1, hbrk1, hperm1, hphys1, hproc1, hv1,
      hpres1, hFlow1, hsc1, hav1, hfr1, hhead1, h2f, hr1, hQ⟩
    exact ⟨st1, g1, hg1, hsp1, ⟨hproc1, hbrk1, hv1⟩, hperm1, hphys1,
      hpres1, hFlow1, hsc1, hav1, hfr1, hhead1, h2f, hr1, hQ⟩
  · refine SepWP.mono (tierCAllocatorVm_slot_rotate inflight sc γ brkStart liveCost peakCost st g s F
      hwf hg hsc hGsc hAv0 hFr0 hHead hpc hrun h1 h2 h3) ?_
    rintro sf Q _ _ ⟨st1, g1, hg1, hsp1, hbrk1, hperm1, hphys1, hproc1, hv1,
      hpres1, _hgroups, _hbytes, _hmeta, hsc1, hav1, hfr1, hhead1, _hact, h2f, _h4f, hr1, hQ⟩
    exact ⟨st1, g1, hg1, hsp1, ⟨hproc1, hbrk1, hv1⟩, hperm1, hphys1,
      hpres1, TierCSlotClaimsPres.of_groups _hgroups, hsc1, hav1, hfr1, hhead1, h2f, fun r r0 _ r2 r4 => hr1 r r0 r2 r4, hQ⟩

end CaseStudies.AlloyRlp.Proofs
