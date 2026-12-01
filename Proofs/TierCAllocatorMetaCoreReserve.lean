module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The hardware reserve length equals the natural batch size in the
actual exhausted concrete state. WF supplies the shift and size bounds. -/
theorem tierCAllocatorMetaReserve_geometry {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) :
    let scale := 2#64 <<< (st.ctx.metaAllocShift.toNat % 64)
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    scale = BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∧
    (4096#64 * scale).toNat = len ∧ 8192 ≤ len ∧ len ≤ 2^48 ∧
    4096 ∣ len ∧ len ≤ allocMetaByteBound peakCost := by
  have havail : st.availMetaPages = [] := by
    rw [hw.guard_avail_wf.2.2.1, hcount]
    rfl
  obtain ⟨hm, hlo, hhi, hdvd, hbound⟩ := slowPathC_prep_bounds hw hinflight hfree hbump havail
  dsimp only
  have hscale : 2#64 <<< (st.ctx.metaAllocShift.toNat % 64) =
      BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : st.ctx.metaAllocShift.toNat < 64), Nat.shiftLeft_eq,
      show 2 * 2 ^ st.ctx.metaAllocShift.toNat = 2 ^ (st.ctx.metaAllocShift.toNat + 1) by
        rw [Nat.pow_succ]; omega]
  refine ⟨hscale, ?_, hlo, hhi, hdvd, hbound⟩
  rw [hscale, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Every concrete core resource except the single context shift word read
by the reserve setup. The split is exact and has an exact inverse. -/
def tierCAllocatorCoreWithoutShift (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (st : MallocngSt) : SepProp :=
  MallocngLiveAuth γ st.liveMap ∗
  (A.ctx ↦₆₄ st.ctx.secret) ∗ ((A.ctx + 8#64) ↦₃₂ st.ctx.initDone) ∗
  ((A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗ ((A.ctx + 16#64) ↦₆₄ st.ctx.freeMetaHead) ∗
  ((A.ctx + 24#64) ↦₆₄ st.ctx.availMeta) ∗ ((A.ctx + 32#64) ↦₆₄ st.ctx.availMetaCount) ∗
  ((A.ctx + 40#64) ↦₆₄ st.ctx.availMetaAreaCount) ∗
  ((A.ctx + 56#64) ↦₆₄ st.ctx.metaAreaHead) ∗ ((A.ctx + 64#64) ↦₆₄ st.ctx.metaAreaTail) ∗
  ((A.ctx + 72#64) ↦₆₄ st.ctx.availMetaAreas) ∗ ((A.ctx + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
  ((A.ctx + 920#64) ↦₆₄ st.ctx.brk) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

theorem tierCAllocatorCore_split_shift {inflight : Nat} {γ : GhostName}
    {A : VerifiedLibraries.Mallocng.MallocngAddrs} {brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st =
      ((A.ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ tierCAllocatorCoreWithoutShift γ A st := by
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  unfold MallocngCoreStInflightA
  rw [pure_sepConj_of_true hw, hctx]
  simp only [CtxCells, tierCAllocatorCoreWithoutShift]
  ac_rfl

/-- Actual reserve setup, BL, standard mmap SVC, errno wrapper and RET over
the entire old concrete core. The new batch's returned protected ownership
proves disjointness from every current dynamic root. Physical conservation,
exact permissions and all old resources are retained; actual no-gap OOM is
unchanged. The enclosing metadata frame is supplied by the caller's frame. -/
theorem tierCAllocatorVm_meta_core_reserve [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (errno : BitVec 32)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64)
    (hpc : s0.pc = tierCMetaMapPl25.base + 324#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let scale := BitVec.ofNat 64 (2 ^ (st.ctx.metaAllocShift.toNat + 1))
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (tierCMetaMapPl25.base + 368#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved ((s0.writeReg64 .x22 scale).writeReg64 .x23
          (nestedMpl.ρ "__malloc_context")) sf ∧
        ∃ mb : BitVec 64, sf.readReg64 .x0 = mb ∧ mb ≠ 0#64 ∧ mb ≠ -1#64 ∧
          4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
          (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 mb len) ∧
          MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
          sf.mem.perm = ((s0.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone).perm ∧
          sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧ s0.mem.canMap mb len = true ∧
          (Q ⊢ (mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗
            MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
            stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)))
      (fun sf => (tierCAllocatorVmMmapReserveSpec s0.tpidrEl0 errno len).onOom () s0 sf) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  obtain ⟨hscale, hlen, hlo, hhi, hdvd, _⟩ :=
    tierCAllocatorMetaReserve_geometry hw hinflight hfree hbump hcount
  have hraw : (s0.readReg64 .x24 * (2#64 <<< (st.ctx.metaAllocShift.toNat % 64))).toNat = len := by
    rw [hx24]; exact hlen
  have hcall := tierCAllocatorVm_meta_reserve_return s0 st.ctx.metaAllocShift errno
    hpc hrun hsp hcl hx20 (by rw [hraw]; omega) (by rw [hraw]; omega)
  simp only [hx24] at hcall
  simp only [hlen] at hcall
  simp only [hscale] at hcall
  have hf := heapVecU8_frame hcall (F := tierCAllocatorCoreWithoutShift γ A st)
  refine SepWP.weaken_pre ?_ (SepWP.seq hf ?_)
  · rw [tierCAllocatorCore_split_shift hwA]
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
    sep_entail
  · intro sf Q hpcf hrunf ⟨Qr, ⟨hspf, hcsf, her⟩, heframe⟩
    apply SepWP.weaken_pre heframe
    apply SepWP.weaken_pre (sepConj_mono_left her)
    simp only [tierCAllocatorVmMmapReserveSpec, pageAlignUp_of_dvd hdvd,
      sepExists_sepConj_left, sepConj_assoc]
    apply SepWP.exists_elim
    intro mb
    apply SepWP.pure_elim
    rintro ⟨hproc, hbrkf, h0f, hne0, hneneg, hal, hfit, hdelta, hperm, hphys, hconserve, hcan⟩
    apply SepWP.with_sat
    rintro ⟨R, hm⟩
    have havail : st.availMetaPages = [] := by
      rw [hw.guard_avail_wf.2.2.1, hcount]; rfl
    have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
      hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
    have hmDom : sf.mem ⊨ (mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗
        (A.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        MappedSet st.masterDom (OwnedMappedByte st) ∗
        (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          MallocngLiveAuth γ st.liveMap ∗ (A.lock ↦₃₂ 0#32) ∗
          (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
          ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗ R) := by
      apply Satisfies.of_entails hm
      rw [hctx]
      simp only [tierCAllocatorCoreWithoutShift, CtxCells, A, tierCAllocator_addrs,
        heapMallocngAddrs, mallocngAddrsOfPlacement]
      sep_entail
    have hdisj := disjoint_protNone_batch hwA havail hal hlo hfit hmDom
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, mb, h0f, hne0, hneneg, hal, hfit, hdisj,
      hproc, hbrkf, hperm, hphys, hconserve, hcan, ?_⟩
    rw [tierCAllocatorCore_split_shift hwA]
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
