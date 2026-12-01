module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyTransition

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual lazy success activation/link/header/slot writes and full saved
ABI restoration/RET. The actual decommitted guard and zero metadata page
rebuild full successor WF/core from the original zero-state model. All static,
auxv/ghost resources are preserved; no initialized transient WF is assumed. -/
theorem tierCAllocatorVm_meta_lazy_rebuild [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (secret : BitVec 64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 0#32)
    (hfit : (brkStart + 8192#64).toNat ≤ 2^48)
    (hbrk : s0.brk = brkStart + 8192#64)
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = brkStart + 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let ap := brkStart + 4096#64
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      ((brkStart ↦ₙ List.replicate 4096 0#8) ∗ (ap ↦ₛ List.replicate 4096 0#8) ∗
        tierCAllocatorMetaPendingCore γ A st
          { st.ctx with secret := secret, initDone := 1#32, availMetaAreaCount := 1#64, brk := brkStart + 8192#64 } ∗
        tierCAllocatorMetaSaved s0.sp saved)
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaSaved s0.sp saved ∗ ((ap + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterLazy st brkStart secret))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterLazy st brkStart secret
  let ap := brkStart + 4096#64
  obtain ⟨_, _, hwAfter, _, hOldRw, hOldPn, hrw, hpn, hmp⟩ :=
    tierCAllocatorMetaAfterLazy_transition hw hinflight hinit secret hfit
  have hwAfterA : MallocngWFInflight (inflight + 1) A.base brkStart s0.brk liveCost peakCost after := by
    rw [hbrk]
    exact hwAfter
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwAfter.ctx_lens.1 hwAfter.ctx_lens.2.1
    hwAfter.ctx_lens.2.2.1 hwAfter.ctx_lens.2.2.2.1 (by rw [hwAfter.ctx_lens.2.2.2.2.1]; rfl)
  have hz := (hw.initZero_wf hinit).1
  have htail : st.ctx.metaAreaTail = 0#64 := by rw [hz]; rfl
  have hhead : st.ctx.metaAreaHead = 0#64 := by rw [hz]; rfl
  have hcount : st.ctx.availMetaAreaCount = 0#64 := by rw [hz]; rfl
  have hcall := tierCAllocatorVm_meta_activate_return s0 ap secret 0#64
    0#64 st.ctx.availMeta st.ctx.availMetaCount 1#64 st.ctx.availMetaAreas
    0#64 0#64 0#64 0#64
    (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21)
    (saved.readReg64 .x22) (saved.readReg64 .x23) (saved.readReg64 .x24)
    (saved.readReg64 .fp) (saved.readReg64 .lr) 0#32 hpc hrun hsp hcl hx20 hx21
  simp only [↓reduceIte] at hcall
  have hpostCore : MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after =
      MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx after.ctx ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ((ap ↦ₛ metaHdrBytes secret 0#64) ∗ ((ap + 64#64) ↦ₛ List.replicate 4032 0#8)) ∗
      (brkStart ↦ₙ List.replicate 4096 0#8) ∗ MappedSet st.masterDom (OwnedMappedByte st) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwAfterA, hctxAfter, ← hrw, ← hpn, hmp]
    rfl
  rw [hpostCore]
  unfold tierCAllocatorMetaPendingCore
  rw [hOldRw, hOldPn, zeroPage_eq_metaArea_cells, zero40_eq_cells, metaHdrBytes_eq_cells]
  refine SepWP.done_sepPost hcall (by
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs]
    simp only [CtxCells, tierCAllocatorMetaSaved, mallocngAddrsOfPlacement, htail, hhead, ctxMiddleBytes]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [A, tierCAllocator_addrs, heapMallocngAddrs]
    simp only [CtxCells, tierCAllocatorMetaSaved, mallocngAddrsOfPlacement,
      after, tierCAllocatorMetaAfterLazy, ctxMiddleBytes, hcount,
      BitVec.add_assoc, BitVec.reduceAdd, ap]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
