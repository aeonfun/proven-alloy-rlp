module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSecretState
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaExhausted

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Concrete ownership during lazy initialization, with the exact current
context cells and all original dynamic/ghost/auxv resources. The full WF is
retained for the original state: setting initDone before brk initialization
is an actual transient which does not yet satisfy the initialized brk invariant. -/
def tierCAllocatorMetaPendingCore (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (st : MallocngSt) (ctx : CtxFields) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx ctx ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

/-- Exact opening of the original full core for lazy initialization. -/
theorem tierCAllocatorMetaPendingCore_open {inflight : Nat} {γ : GhostName}
    {A : VerifiedLibraries.Mallocng.MallocngAddrs} {brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st =
      tierCAllocatorMetaPendingCore γ A st st.ctx := by
  unfold MallocngCoreStInflightA tierCAllocatorMetaPendingCore
  rw [pure_sepConj_of_true hw, ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1
    hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)]

/-- The complete actual secret initializer over the full concrete core. The
real auxv predicate is opened and restored internally, every unrelated core
resource is framed, and the returned context contains the chosen secret and
initDone=1. No initialized WF is asserted for the transient brk=0 state. -/
theorem tierCAllocatorVm_meta_secret_core [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (saved21 saved22 oldScratch : BitVec 64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaInitPl25.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 28#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 72#64) ↦₆₄ oldScratch))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x19 (sf.readReg64 .x19)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        ∃ secret : BitVec 64, Q ⊢
          tierCAllocatorMetaPendingCore γ A st { st.ctx with secret := secret, initDone := 1#32 } ∗
          ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗ ((s0.sp + 72#64) ↦₆₄ secret)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  rw [tierCAllocatorMetaPendingCore_open hwA]
  have hcall := tierCAllocatorVm_meta_secret_state s0 γ st.auxvPtr st.auxvSnap
    st.ctx.secret saved21 saved22 oldScratch hpc hrun hsp hcl hx20
  let F := MallocngLiveAuth γ st.liveMap ∗
    ((A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((A.ctx + 16#64) ↦₆₄ st.ctx.freeMetaHead) ∗ ((A.ctx + 24#64) ↦₆₄ st.ctx.availMeta) ∗
    ((A.ctx + 32#64) ↦₆₄ st.ctx.availMetaCount) ∗
    ((A.ctx + 40#64) ↦₆₄ st.ctx.availMetaAreaCount) ∗
    ((A.ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
    ((A.ctx + 56#64) ↦₆₄ st.ctx.metaAreaHead) ∗ ((A.ctx + 64#64) ↦₆₄ st.ctx.metaAreaTail) ∗
    ((A.ctx + 72#64) ↦₆₄ st.ctx.availMetaAreas) ∗ ((A.ctx + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
    ((A.ctx + 920#64) ↦₆₄ st.ctx.brk) ∗
    (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)
  refine SepWP.weaken_pre ?_ (SepWP.mono (heapVecU8_frame hcall (F := F)) ?_
    (by wp_close_oom_default))
  · simp only [F, tierCAllocatorMetaPendingCore, CtxCells, A, tierCAllocator_addrs,
      heapMallocngAddrs, mallocngAddrsOfPlacement, hinit]
    sep_entail
  · intro sf Q _ _ ⟨Qr, hp, heframe⟩
    rcases hp with ⟨hspf, hcsf, hprocf, hpermf, hphysf, hbrkf, secret, her⟩
    refine ⟨hspf, hcsf, hprocf, hpermf, hphysf, hbrkf, secret, ?_⟩
    apply Entails.trans heframe
    apply Entails.trans (sepConj_mono_left her)
    simp only [F, tierCAllocatorMetaPendingCore, CtxCells, A, tierCAllocator_addrs,
      heapMallocngAddrs, mallocngAddrsOfPlacement, ctxMiddleBytes]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
