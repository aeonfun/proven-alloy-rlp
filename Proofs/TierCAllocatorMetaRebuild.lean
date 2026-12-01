module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaTransition
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Concrete core between promotion and activation: original context/RW
bytes and the exact protected remainder after retiring the promoted page.
The mapping reservation set is preserved by activation. -/
def tierCAllocatorMetaActivationMemory (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st after : MallocngSt) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

/-- Original eight saved stack words of the slow metadata frame. -/
def tierCAllocatorMetaSaved (sp : BitVec 64) (saved : State) : SepProp :=
  (sp ↦₆₄ saved.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ saved.readReg64 .lr) ∗
  ((sp + 16#64) ↦₆₄ saved.readReg64 .x19) ∗ ((sp + 24#64) ↦₆₄ saved.readReg64 .x20) ∗
  ((sp + 32#64) ↦₆₄ saved.readReg64 .x21) ∗ ((sp + 40#64) ↦₆₄ saved.readReg64 .x22) ∗
  ((sp + 48#64) ↦₆₄ saved.readReg64 .x23) ∗ ((sp + 56#64) ↦₆₄ saved.readReg64 .x24)

def tierCAllocatorMetaRestored (s saved : State) : State :=
  (((((((s.writeReg64 .x19 (saved.readReg64 .x19)).writeReg64 .x20
    (saved.readReg64 .x20)).writeReg64 .x21 (saved.readReg64 .x21)).writeReg64 .x22
    (saved.readReg64 .x22)).writeReg64 .x23 (saved.readReg64 .x23)).writeReg64 .x24
    (saved.readReg64 .x24)).writeReg64 .fp (saved.readReg64 .fp))

/-- The real activation/slot reservation suffix rebuilds full concrete WF
and core ownership, including the exact new protected remainder, mapping
tokens and all untouched groups. The fresh 40-byte slot is carved out and
returned separately. Both empty and existing metadata-page lists are covered.
No whole-stock loading, allocator contract or allocation-success premise. -/
theorem tierCAllocatorVm_meta_rebuild [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = st.ctx.availMetaAreas) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      ((st.ctx.availMetaAreas ↦ₛ List.replicate 4096 0#8) ∗
        tierCAllocatorMetaActivationMemory γ A st after ∗ tierCAllocatorMetaSaved s0.sp saved)
      (sepPost (fun sf => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaSaved s0.sp saved ∗
          ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
  let ap := st.ctx.availMetaAreas
  obtain ⟨hpage, hslot, hwAfter, hgroups, hpn, htail, hrw, hmapped⟩ :=
    tierCAllocatorMetaAfterReuse_transition hw hinflight hinit hfree hbump hcount
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwAfter.ctx_lens.1 hwAfter.ctx_lens.2.1
    hwAfter.ctx_lens.2.2.1 hwAfter.ctx_lens.2.2.2.1 (by rw [hwAfter.ctx_lens.2.2.2.2.1]; rfl)
  have hwAfterA : MallocngWFInflight (inflight + 1) A.base brkStart s0.brk liveCost peakCost after :=
    hwAfter
  have hcall := tierCAllocatorVm_meta_activate_return s0 ap st.ctx.secret st.ctx.metaAreaTail
    0#64 st.ctx.availMeta st.ctx.availMetaCount st.ctx.availMetaAreaCount st.ctx.availMetaAreas
    st.ctx.metaAreaHead 0#64 0#64 0#64
    (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21)
    (saved.readReg64 .x22) (saved.readReg64 .x23) (saved.readReg64 .x24)
    (saved.readReg64 .fp) (saved.readReg64 .lr) 0#32 hpc hrun hsp hcl hx20 hx21
  have hpostCore : MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after =
      MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx after.ctx ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap after.masterDom (OwnedRwByte after) after.byteVal ∗
      ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwAfterA, hctxAfter, hmapped]
    rfl
  rw [hpostCore, ← hrw]
  unfold tierCAllocatorMetaActivationMemory
  rw [hctx, zeroPage_eq_metaArea_cells, zero40_eq_cells, metaHdrBytes_eq_cells]
  have hCtxEqs := metaAreas_ctx_eqs hw (st' := after) (ap := ap) rfl rfl rfl rfl rfl
  by_cases hnil : st.metaAreas = []
  · have htail0 : st.ctx.metaAreaTail = 0#64 := (hCtxEqs.2.2.2.2.1 hnil).1
    have hbv : tierCAllocatorMetaLinkedBytes st = st.byteVal := by
      simp only [tierCAllocatorMetaLinkedBytes, hnil, ne_eq, not_true_eq_false, ↓reduceDIte]
    rw [hbv]
    simp only [htail0, ↓reduceIte] at hcall
    refine SepWP.done_sepPost hcall (by
      simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs,
        heapMallocngAddrs, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, htail0]
      sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact hp
    · simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs, heapMallocngAddrs,
        after, tierCAllocatorMetaAfterReuse, ctxMiddleBytes, BitVec.add_assoc, BitVec.reduceAdd]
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
      simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs,
        heapMallocngAddrs, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, htailEq]
      sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact hp
    · have hhead : st.ctx.metaAreaHead =
          (match st.metaAreas with | [] => ap | hd :: _ => hd.base) :=
        (hCtxEqs.2.2.2.2.2 hnil).2.1
      simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs, heapMallocngAddrs,
        after, tierCAllocatorMetaAfterReuse, ctxMiddleBytes, BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [ap] at hhead
      rw [hhead]
      simp only [mallocngAddrsOfPlacement]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
