module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkTransition
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaRebuild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact context after the original successful-growth commit, before page
activation. Count=1 denotes the freshly mapped page. -/
def tierCAllocatorMetaBrkContext (st : MallocngSt) (brk : BitVec 64) : CtxFields :=
  { st.ctx with availMetaAreaCount := 1#64, brk := brk + 4096#64 }

/-- All old concrete core resources after growth/context commit. The new
zero page is owned separately; no terminal-state invariant is assumed. -/
def tierCAllocatorMetaBrkActivationMemory (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (brk : BitVec 64) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ (tierCAllocatorMetaBrkContext st brk).toBytes) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

/-- Successful actual brk activation through every link/header/slot write,
full saved-register restoration and RET, rebuilding exact full concrete WF/core
at the new break. Both empty and existing-tail metadata lists are covered. -/
theorem tierCAllocatorVm_meta_brk_rebuild [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ -1#64) (hfit : (brk + 4096#64).toNat ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 brk 4096)
    (hbrk : s0.brk = brk + 4096#64)
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = brk) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterBrk st brk
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      ((brk ↦ₛ List.replicate 4096 0#8) ∗
        tierCAllocatorMetaBrkActivationMemory γ A st brk ∗ tierCAllocatorMetaSaved s0.sp saved)
      (sepPost (fun sf => sf.readReg64 .x0 = brk + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaSaved s0.sp saved ∗
          ((brk + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterBrk st brk
  let ap := brk
  obtain ⟨hpage, hslot, hwAfter, hgroups, htail, hOldRw, hrw, hpn, hmapped⟩ :=
    tierCAllocatorMetaAfterBrk_transition hw hinflight hinit hfree hbump hneg hfit hdisj
  have hctx := ctx_toBytes_eq_cells A.ctx (tierCAllocatorMetaBrkContext st brk) hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by change st.ctx.seqPad.length = 7; rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwAfter.ctx_lens.1 hwAfter.ctx_lens.2.1
    hwAfter.ctx_lens.2.2.1 hwAfter.ctx_lens.2.2.2.1 (by rw [hwAfter.ctx_lens.2.2.2.2.1]; rfl)
  have hwAfterA : MallocngWFInflight (inflight + 1) A.base brkStart s0.brk liveCost peakCost after :=
    by simpa only [A, tierCAllocator_addrs, after, hbrk] using hwAfter
  have hcall := tierCAllocatorVm_meta_activate_return s0 ap st.ctx.secret st.ctx.metaAreaTail
    0#64 st.ctx.availMeta st.ctx.availMetaCount 1#64 st.ctx.availMetaAreas
    st.ctx.metaAreaHead 0#64 0#64 0#64
    (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21)
    (saved.readReg64 .x22) (saved.readReg64 .x23) (saved.readReg64 .x24)
    (saved.readReg64 .fp) (saved.readReg64 .lr) 0#32 hpc hrun hsp hcl hx20 hx21
  have hpostCore : MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after =
      MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx after.ctx ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwAfterA, hctxAfter]
    change ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal = _ at hpn
    change MappedSet after.masterDom (OwnedMappedByte after) = _ at hmapped
    rw [hpn, hmapped]
    rfl
  rw [hpostCore, ← hrw]
  unfold tierCAllocatorMetaBrkActivationMemory
  rw [← hOldRw, hctx, zeroPage_eq_metaArea_cells, zero40_eq_cells, metaHdrBytes_eq_cells]
  have hCtxEqs := metaAreas_ctx_eqs hw (st' := after) (ap := ap) rfl rfl rfl rfl rfl
  by_cases hnil : st.metaAreas = []
  · have htail0 : st.ctx.metaAreaTail = 0#64 := (hCtxEqs.2.2.2.2.1 hnil).1
    have hbv : tierCAllocatorMetaBrkLinkedBytes st brk = tierCAllocatorMetaNewBrkBytes st brk := by
      simp only [tierCAllocatorMetaBrkLinkedBytes, hnil, ne_eq, not_true_eq_false, ↓reduceDIte]
    rw [hbv]
    simp only [htail0, ↓reduceIte] at hcall
    refine SepWP.done_sepPost hcall (by
      simp only [CtxCells, tierCAllocatorMetaBrkContext, tierCAllocatorMetaSaved, A, tierCAllocator_addrs,
        heapMallocngAddrs, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, htail0]
      sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact hp
    · simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs, heapMallocngAddrs,
        after, tierCAllocatorMetaAfterBrk, ctxMiddleBytes, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, hnil]
      sep_entail
  · obtain ⟨hextract, habsorb⟩ := htail hnil
    rw [hextract, ← habsorb, metaHdrBytes_eq_cells, metaHdrBytes_eq_cells]
    have htailEq : st.ctx.metaAreaTail = (st.metaAreas.getLast hnil).base :=
      (hCtxEqs.2.2.2.2.2 hnil).1
    have htailNe : st.ctx.metaAreaTail ≠ 0#64 := by
      have hlo := (hw.metaAreas_wf.2.1 _ (List.getLast_mem hnil)).1
      rw [← htailEq] at hlo
      intro hz
      rw [hz] at hlo
      contradiction
    simp only [htailNe, ↓reduceIte] at hcall
    rw [htailEq] at hcall
    refine SepWP.done_sepPost hcall (by
      simp only [CtxCells, tierCAllocatorMetaBrkContext, tierCAllocatorMetaSaved, A, tierCAllocator_addrs,
        heapMallocngAddrs, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, htailEq]
      sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact hp
    · have hhead : st.ctx.metaAreaHead =
          (match st.metaAreas with | [] => ap | hd :: _ => hd.base) :=
        (hCtxEqs.2.2.2.2.2 hnil).2.1
      simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs, heapMallocngAddrs,
        after, tierCAllocatorMetaAfterBrk, ctxMiddleBytes, BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [ap] at hhead
      rw [hhead]
      simp only [mallocngAddrsOfPlacement]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
