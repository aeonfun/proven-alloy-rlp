module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveCommit
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaRebuild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Memory after reserve commit and page promotion. All old RW bytes,
the exact new protected remainder and mapping tokens await activation. -/
def tierCAllocatorMetaReserveActivationMemory (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (st : MallocngSt) (mb : BitVec 64) : SepProp :=
  let after := tierCAllocatorMetaAfterReserve st mb
  MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ (tierCAllocatorMetaReserveContext st mb).toBytes) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal ∗
  MappedSet after.masterDom (OwnedMappedByte after)

/-- New-batch activation through every link/header/slot write, saved-register
restoration and RET. The exact new protected remainder and mapping ownership
rebuild the full concrete successor core, including both metadata tail cases. -/
theorem tierCAllocatorVm_meta_reserve_rebuild [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart mb : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) (hneg : st.ctx.brk = -1#64)
    (hne : mb ≠ 0#64) (hal : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = mb + 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReserve st mb
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (((mb + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗
        tierCAllocatorMetaReserveActivationMemory γ A st mb ∗ tierCAllocatorMetaSaved s0.sp saved)
      (sepPost (fun sf => sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaSaved s0.sp saved ∗
          (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterReserve st mb
  let ap := mb + 4096#64
  obtain ⟨hslot, hwAfter, hgroups, hpn, htail, hOldRw, hrw, hmapped⟩ :=
    tierCAllocatorMetaAfterReserve_transition hw hinflight hinit hfree hbump hcount hneg
      mb hne hal hfit hdisj
  have havail : st.availMetaPages = [] := by
    rw [hw.guard_avail_wf.2.2.1, hcount]; rfl
  obtain ⟨hm, hlo, hhi, _, _⟩ := slowPathC_prep_bounds hw hinflight hfree hbump havail
  have hshift : st.ctx.metaAllocShift + 1#64 =
      BitVec.ofNat 64 (st.ctx.metaAllocShift.toNat + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hcnt : (BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)) - 1#64) - 1#64 =
      BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1) - 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hctx := ctx_toBytes_eq_cells A.ctx (tierCAllocatorMetaReserveContext st mb) hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by change st.ctx.seqPad.length = 7; rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxFields : after.ctx = { st.ctx with
      availMeta := ap + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1) - 2)
      metaAllocShift := BitVec.ofNat 64 (st.ctx.metaAllocShift.toNat + 1)
      metaAreaHead := (match st.metaAreas with | [] => ap | hd :: _ => hd.base)
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64 } := rfl
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwAfter.ctx_lens.1 hwAfter.ctx_lens.2.1
    hwAfter.ctx_lens.2.2.1 hwAfter.ctx_lens.2.2.2.1 (by rw [hwAfter.ctx_lens.2.2.2.2.1]; rfl)
  have hwAfterA : MallocngWFInflight (inflight + 1) A.base brkStart s0.brk liveCost peakCost after :=
    hwAfter
  have hcall := tierCAllocatorVm_meta_activate_return s0 ap st.ctx.secret st.ctx.metaAreaTail
    0#64 st.ctx.availMeta st.ctx.availMetaCount
    (BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)) - 1#64) (mb + 4096#64)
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
      MappedSet after.masterDom (OwnedMappedByte after) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwAfterA, hctxAfter]
    rfl
  rw [hpostCore, ← hrw]
  unfold tierCAllocatorMetaReserveActivationMemory
  rw [← hOldRw, hctx, zeroPage_eq_metaArea_cells, zero40_eq_cells, metaHdrBytes_eq_cells]
  have hCtxEqs := metaAreas_ctx_eqs hw (st' := after) (ap := ap) rfl rfl rfl rfl rfl
  by_cases hnil : st.metaAreas = []
  · have htail0 : st.ctx.metaAreaTail = 0#64 := (hCtxEqs.2.2.2.2.1 hnil).1
    have hbv : tierCAllocatorMetaReserveLinkedBytes st mb = tierCAllocatorMetaReserveBytes st mb := by
      simp only [tierCAllocatorMetaReserveLinkedBytes, hnil, ne_eq, not_true_eq_false, ↓reduceDIte]
    rw [hbv]
    simp only [htail0, ↓reduceIte] at hcall
    refine SepWP.done_sepPost hcall (by
      simp only [CtxCells, tierCAllocatorMetaReserveContext, tierCAllocatorMetaSaved, A, tierCAllocator_addrs,
        heapMallocngAddrs, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, htail0]
      sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact hp
    · simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs, heapMallocngAddrs,
        hctxFields, tierCAllocatorMetaReserveContext, ctxMiddleBytes, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, hnil, hshift, hcnt]
      simp only [ap, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq (by ac_rfl)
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
      simp only [CtxCells, tierCAllocatorMetaReserveContext, tierCAllocatorMetaSaved, A, tierCAllocator_addrs,
        heapMallocngAddrs, BitVec.add_assoc, BitVec.reduceAdd]
      simp only [mallocngAddrsOfPlacement, htailEq]
      sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact hp
    · have hhead : st.ctx.metaAreaHead =
          (match st.metaAreas with | [] => ap | hd :: _ => hd.base) :=
        (hCtxEqs.2.2.2.2.2 hnil).2.1
      simp only [CtxCells, tierCAllocatorMetaSaved, A, tierCAllocator_addrs, heapMallocngAddrs,
        hctxFields, tierCAllocatorMetaReserveContext, ctxMiddleBytes, BitVec.add_assoc, BitVec.reduceAdd]
      dsimp only [ap] at hhead
      rw [hhead]
      simp only [mallocngAddrsOfPlacement, hshift, hcnt]
      simp only [ap, BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq (by ac_rfl)

end CaseStudies.AlloyRlp.Proofs
