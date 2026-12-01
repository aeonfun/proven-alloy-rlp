module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyFromEntry
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaMappedLazy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- All concrete pending ownership except the single context brk word. -/
def tierCAllocatorMetaPendingBrkFrame (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (c : CtxFields) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗
  (A.ctx ↦₆₄ c.secret) ∗ ((A.ctx + 8#64) ↦₃₂ c.initDone) ∗
  ((A.ctx + 12#64) ↦₃₂ c.mmapCounter) ∗ ((A.ctx + 16#64) ↦₆₄ c.freeMetaHead) ∗
  ((A.ctx + 24#64) ↦₆₄ c.availMeta) ∗ ((A.ctx + 32#64) ↦₆₄ c.availMetaCount) ∗
  ((A.ctx + 40#64) ↦₆₄ c.availMetaAreaCount) ∗ ((A.ctx + 48#64) ↦₆₄ c.metaAllocShift) ∗
  ((A.ctx + 56#64) ↦₆₄ c.metaAreaHead) ∗ ((A.ctx + 64#64) ↦₆₄ c.metaAreaTail) ∗
  ((A.ctx + 72#64) ↦₆₄ c.availMetaAreas) ∗ ((A.ctx + 80#64) ↦ₛ ctxMiddleBytes c) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

/-- Open just the word changed by the actual lazy brk query. -/
theorem tierCAllocatorMetaPendingCore_brk_open (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (c : CtxFields) :
    tierCAllocatorMetaPendingCore γ A st c ⊢
      ((A.ctx + 920#64) ↦₆₄ c.brk) ∗ tierCAllocatorMetaPendingBrkFrame γ A st c := by
  simp only [tierCAllocatorMetaPendingCore, tierCAllocatorMetaPendingBrkFrame, CtxCells]
  sep_entail

/-- Restore the entire pending core with the exact context brk store. -/
theorem tierCAllocatorMetaPendingCore_brk_close (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (c : CtxFields)
    (brk : BitVec 64) :
    ((A.ctx + 920#64) ↦₆₄ brk) ∗ tierCAllocatorMetaPendingBrkFrame γ A st c ⊢
      tierCAllocatorMetaPendingCore γ A st { c with brk := brk } := by
  simp only [tierCAllocatorMetaPendingCore, tierCAllocatorMetaPendingBrkFrame, CtxCells,
    ctxMiddleBytes]
  sep_entail

/-- Exact mapped-growth result of the complete lazy query/setup/SVC over
all pending concrete ownership, with an actual reached-SVC witness. -/
def tierCAllocatorMetaLazyCorePost [RlpTierCHeapPlaced]
    (s0 : State) (γ : GhostName) (st : MallocngSt) (secret : BitVec 64)
    (sf : State) (Q : SepProp) : Prop :=
  ∃ sm : State,
        Steps (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none)) s0 sm ∧
        sm.pc = tierCMetaGrowPl25.base + 464#64 ∧ sm.status = .Running ∧
        sm.brk = s0.brk ∧ sm.mem.perm = s0.mem.perm ∧ sm.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧
        sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x22 = s0.brk + 8192#64 ∧
        CalleeSavedPreserved (s0.writeReg64 .x22 (s0.brk + 8192#64)) sf ∧
        (Q ⊢ tierCAllocatorVmMetaMappedGrowthPost sm (s0.brk + 8192#64) sf ∗
          tierCAllocatorMetaPendingCore γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) st { st.ctx with secret := secret, initDone := 1#32, brk := s0.brk })

/-- Real lazy brk query, checked page arithmetic, context store and growing
SVC against all original concrete ownership. The original zero-state WF
supplies alignment/bounds; actual kernel rejection at the 48-bit ceiling is
retained. Successful growth owns the real8192zero bytes, while genuine
physical OOM remains the original checked outcome. No allocator premise. -/
theorem tierCAllocatorVm_meta_lazy_core [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (secret : BitVec 64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaPl25.base + 424#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let c := { st.ctx with secret := secret, initDone := 1#32 }
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 468#64) s0 (tierCAllocatorMetaPendingCore γ A st c)
      (tierCAllocatorMetaLazyCorePost s0 γ st secret)
      (fun sf => ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
        sf.physMemAvail < 8192⌝) := by
  dsimp only [tierCAllocatorMetaLazyCorePost]
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let c := { st.ctx with secret := secret, initDone := 1#32 }
  have hcall := tierCAllocatorVm_meta_lazy_growth_mapped s0 (nestedMpl.ρ "__malloc_context")
    st.ctx.brk hpc hrun hcl hx1 hx24 (Nat.dvd_of_mod_eq_zero hw.brk_bounds.2.2.1)
    (by rw [hbrkStart]; exact hw.brk_bounds.2.2.2.1) (by have := hw.brk_bounds.2.2.2.2; omega)
  have hopen := tierCAllocatorMetaPendingCore_brk_open γ A st c
  have hctx : A.ctx = nestedMpl.ρ "__malloc_context" := by
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
  rw [hctx] at hopen
  have hf := heapVecU8_frame hcall (F := tierCAllocatorMetaPendingBrkFrame γ A st c)
  refine SepWP.weaken_pre hopen (SepWP.mono hf ?_)
  intro sf Q _ _ ⟨Qr, hp, heframe⟩
  rcases hp with ⟨sm, hs, hpcm, hrunm, hbrkm, hpermm, hphysm, hprocm, hspf, h1f, h22f, hcsf, her⟩
  refine ⟨sm, hs, hpcm, hrunm, hbrkm, hpermm, hphysm, hprocm, hspf, h1f, h22f, hcsf, ?_⟩
  apply Entails.trans heframe
  apply Entails.trans (sepConj_mono_left her)
  apply Entails.trans (Q := tierCAllocatorVmMetaMappedGrowthPost sm (s0.brk + 8192#64) sf ∗
    (((A.ctx + 920#64) ↦₆₄ s0.brk) ∗ tierCAllocatorMetaPendingBrkFrame γ A st c))
  · rw [hctx]
    sep_entail
  · exact sepConj_mono_right (tierCAllocatorMetaPendingCore_brk_close γ A st c s0.brk)

end CaseStudies.AlloyRlp.Proofs
