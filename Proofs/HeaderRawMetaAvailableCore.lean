module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaFastCore
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaHelpers2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact initialized available-page transition, without a new mapping. -/
def rawMetaAvailableState (st : MallocngSt) (brkStart brk : BitVec 64) : MallocngSt :=
  let ap := st.ctx.availMetaAreas
  let count := st.ctx.availMetaAreaCount - 1#64
  let bv := if hne : st.metaAreas ≠ [] then
    writeBytesToMap st.byteVal (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap)
    else st.byteVal
  { st with
    ctx := { st.ctx with
      availMeta := ap + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := count
      metaAreaHead := (match st.metaAreas with | [] => ap | hd :: _ => hd.base)
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64 }
    metaAreas := appendMetaArea st.metaAreas ap
    mmapMetaAreas := ((appendMetaArea st.metaAreas ap).map (·.base)).filter
      (fun mb => !decide (InRegion brkStart (brk.toNat - brkStart.toNat) mb))
    availMetaPages := (List.range count.toNat).map
      (fun i => (ap + 4096#64) + BitVec.ofNat 64 (4096 * i))
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({base := ap, next := 0#64} : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    byteVal := writeBytesToMap bv ap (metaHdrBytes st.ctx.secret 0#64) }

/-- Activating a reserved page changes its role, retaining exactly the
original set of dynamic root regions. -/
theorem raw_meta_available_roots
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hnz : st.ctx.availMetaAreaCount ≠ 0#64) (r : BitVec 64 × Nat) :
    r ∈ dynamicRootRegions st ↔
      r ∈ dynamicRootRegions (rawMetaAvailableState st brkStart brk) := by
  let ap := st.ctx.availMetaAreas
  let count := st.ctx.availMetaAreaCount - 1#64
  have hpos : 0 < st.ctx.availMetaAreaCount.toNat :=
    Nat.pos_of_ne_zero fun hz => hnz (BitVec.eq_of_toNat_eq hz)
  have hcount : st.ctx.availMetaAreaCount.toNat = count.toNat + 1 := by
    dsimp only [count]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; exact hpos),
      BitVec.toNat_ofNat]
    omega
  have havail : st.availMetaPages = ap ::
      (rawMetaAvailableState st brkStart brk).availMetaPages := by
    rw [hwf.guard_avail_wf.2.2.1, hcount, List.range_succ_eq_map, List.map_cons,
      Nat.mul_zero, BitVec.add_zero, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp, rawMetaAvailableState, ap, count]
    rw [Nat.mul_succ, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 (4096 * i)), ← BitVec.add_assoc]
  have hmeta : (appendMetaArea st.metaAreas ap).map (fun ma => (ma.base, 4096)) =
      st.metaAreas.map (fun ma => (ma.base, 4096)) ++ [(ap, 4096)] := by
    calc
      _ = ((appendMetaArea st.metaAreas ap).map MetaAreaDesc.base).map
          (fun b => (b, 4096)) := by rw [List.map_map]; rfl
      _ = _ := by rw [(appendMetaArea_props st.metaAreas ap).1, List.map_append, List.map_map]; rfl
  unfold dynamicRootRegions
  rw [havail, List.map_cons]
  simp only [rawMetaAvailableState, hmeta, List.mem_append, List.mem_cons,
    List.not_mem_nil, ap]
  simp only [or_assoc, or_comm, or_left_comm, false_or]

theorem raw_meta_available_no_orphan
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt} {m0 mf : Memory}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hnz : st.ctx.availMetaAreaCount ≠ 0#64)
    (hdelta : MallocngMappedDelta 0 0 m0 mf) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (rawMetaAvailableState st brkStart brk)) m0 mf := by
  intro a hm hsrc
  rcases hsrc with hnew | ⟨r, hr, hin⟩
  · rw [mapped_mono_of_mappedDelta_zero hdelta a hm] at hnew
    contradiction
  · exact ⟨r, (raw_meta_available_roots hwf hnz r).mp hr, hin⟩

theorem raw_meta_header_cells (ap secret next : BitVec 64) :
    (ap ↦ₛ metaHdrBytes secret next) =
      (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ next) ∗
        ((ap + 16#64) ↦₃₂ 101#32) ∗ ((ap + 20#64) ↦₃₂ 0#32) := by
  simp only [metaHdrBytes, pointsToBytes_append, List.length_append, unpack64_length,
    unpack32_length, ← pointsTo64_eq_pointsToBytes, ← pointsTo32_eq_pointsToBytes,
    Nat.reduceAdd, sepConj_assoc]

/-- Extract exactly the old tail link that the real common commit updates,
and retain the rest of its header and the complete old RW map in a frame. -/
theorem raw_meta_tail_link_frame
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (ap : BitVec 64)
    (htail : ∀ hne : st.metaAreas ≠ [],
      let tb := (st.metaAreas.getLast hne).base
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
        ((tb ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
          ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal) ∧
      ((tb ↦ₛ metaHdrBytes st.ctx.secret ap) ∗
          ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal) =
        ByteMap st.masterDom (OwnedRwByte st)
          (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
            (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap) else st.byteVal)) :
    ∃ frame : SepProp,
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
        (if st.ctx.metaAreaTail = 0#64 then emp else (st.ctx.metaAreaTail + 8#64) ↦₆₄ 0#64) ∗ frame ∧
      ((if st.ctx.metaAreaTail = 0#64 then emp else (st.ctx.metaAreaTail + 8#64) ↦₆₄ ap) ∗ frame) =
        ByteMap st.masterDom (OwnedRwByte st)
          (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
            (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap) else st.byteVal) := by
  by_cases hnil : st.metaAreas = []
  · have ht : st.ctx.metaAreaTail = 0#64 := by
      have h := hwf.metaAreas_wf.2.2
      rw [hnil] at h
      exact h.2
    exact ⟨ByteMap st.masterDom (OwnedRwByte st) st.byteVal,
      by simp only [ht, ite_true, emp_sepConj],
      by simp only [ht, ite_true, emp_sepConj, hnil, ne_eq, not_true_eq_false, dite_false]⟩
  · have hctx := metaAreas_ctx_eqs (st' := rawMetaAvailableState st brkStart brk)
      hwf rfl rfl rfl rfl rfl
    obtain ⟨ht, _, hn⟩ := hctx.2.2.2.2.2 hnil
    have hne : st.ctx.metaAreaTail ≠ 0#64 := by
      intro hz
      simp only [hz, BEq.rfl] at hn
      contradiction
    obtain ⟨hex, habs⟩ := htail hnil
    refine ⟨((st.ctx.metaAreaTail ↦₆₄ st.ctx.secret) ∗
      ((st.ctx.metaAreaTail + 16#64) ↦₃₂ 101#32) ∗
      ((st.ctx.metaAreaTail + 20#64) ↦₃₂ 0#32) ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧
        ¬ InRegion st.ctx.metaAreaTail 24 a) st.byteVal), ?_, ?_⟩
    · rw [hex, raw_meta_header_cells]
      rw [ite_eq_right hne]
      simp only [ht]
      sep_frame
    · rw [← habs, raw_meta_header_cells]
      rw [ite_eq_right hne]
      simp only [ht]
      sep_frame

/-- Recover the complete metadata caller frame after the real slow epilogue. -/
theorem raw_meta_slow_stack_recover (entry : State) :
    rawMetaSavedRegs (entry.sp - 80#64) entry ∗ memRegion (entry.sp - 16#64) 16 ∗
      memRegion (entry.sp - 128#64) 48 ∗ memRegion (entry.sp - 224#64) 96 ⊢
    stackFrame entry 224 := by
  unfold stackFrame
  rw [memRegion_split_sub entry.sp 224 96 128,
    memRegion_split_sub entry.sp 128 48 80,
    memRegion_split_sub entry.sp 80 64 16]
  rw [memRegion_cells _ 8 (by decide)]
  cells_unfold
  unfold rawMetaSavedRegs
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right (entry.readReg64 .fp)
  apply Entails.sepExists_right (entry.readReg64 .lr)
  apply Entails.sepExists_right (entry.readReg64 .x19)
  apply Entails.sepExists_right (entry.readReg64 .x20)
  apply Entails.sepExists_right (entry.readReg64 .x21)
  apply Entails.sepExists_right (entry.readReg64 .x22)
  apply Entails.sepExists_right (entry.readReg64 .x23)
  apply Entails.sepExists_right (entry.readReg64 .x24)
  sep_entail

/-- Available metadata-page allocation from the original inflight core,
through the actual mprotect, commit and RET, to the fully resealed core.
The branch tests and every local ownership/range fact come from original WF. -/
theorem raw_meta_available_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hcount : st.ctx.availMetaCount = 0#64) (hpages : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime A tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [(st.ctx.availMetaAreas, 4096)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem ∧
        MallocngNoOrphanMappings (dynamicRootRegions st)
          (dynamicRootRegions (rawMetaAvailableState st s0.brkStart s0.brk)) s0.mem sf.mem)
        (fun sf => ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A s0.brkStart sf.brk liveCost peakCost
            (rawMetaAvailableState st s0.brkStart s0.brk) ∗
          MallocngRuntime A tp ∗ stackFrame s0 224))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
        HeapRwUpgrade s0.mem sf.mem []⌝) := by
  dsimp only
  unfold MallocngCoreStInflightA
  rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hwf
  have hinit : st.ctx.initDone = 1#32 := by
    rcases hwf.initDone_wf with hz | hone
    · have hc : st.ctx.availMetaAreaCount = 0#64 := by rw [(hwf.initZero_wf hz).1]; rfl
      exact (hpages hc).elim
    · exact hone
  have hhead : st.ctx.freeMetaHead = 0#64 := by
    simpa [hfree, CircularDllWf] using hwf.free_bump_metas_wf.1
  have hnobump : st.bumpMetas = [] :=
    (hwf.free_bump_metas_wf.2.2.1).elim And.right fun ⟨hpos, _⟩ => by
      rw [hcount] at hpos
      exact absurd hpos (by decide)
  obtain ⟨⟨_, halign, hfit⟩, _, hwf', _, hpn, htail, habs, hmap⟩ :=
    slowPathA_trans hwf hInflight hinit hfree hnobump hpages
  change MallocngWFInflight (inflight + 1) _ _ _ _ _
    (rawMetaAvailableState st s0.brkStart s0.brk) at hwf'
  change MappedSet (rawMetaAvailableState st s0.brkStart s0.brk).masterDom
    (OwnedMappedByte (rawMetaAvailableState st s0.brkStart s0.brk)) =
      MappedSet st.masterDom (OwnedMappedByte st) at hmap
  change ((st.ctx.availMetaAreas ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
    ((st.ctx.availMetaAreas + 64#64) ↦ₛ List.replicate 4032 0#8) ∗
    ByteMap st.masterDom (OwnedRwByte st)
      (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
        (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret st.ctx.availMetaAreas)
        else st.byteVal)) =
    ByteMap (rawMetaAvailableState st s0.brkStart s0.brk).masterDom
      (OwnedRwByte (rawMetaAvailableState st s0.brkStart s0.brk))
      (rawMetaAvailableState st s0.brkStart s0.brk).byteVal at habs
  obtain ⟨frame, hex, hframe⟩ := raw_meta_tail_link_frame hwf st.ctx.availMetaAreas htail
  have hctx := metaAreas_ctx_eqs (st' := rawMetaAvailableState st s0.brkStart s0.brk)
    hwf rfl rfl rfl rfl rfl
  have hnewhead : (if st.ctx.metaAreaTail = 0#64 then st.ctx.availMetaAreas
      else st.ctx.metaAreaHead) = (rawMetaAvailableState st s0.brkStart s0.brk).ctx.metaAreaHead := by
    by_cases hn : st.metaAreas = []
    · simp only [(hctx.2.2.2.2.1 hn).1, ite_true]
      exact (hctx.2.2.2.2.1 hn).2.symm
    · have hne : st.ctx.metaAreaTail ≠ 0#64 := by
        intro hz
        have hf := (hctx.2.2.2.2.2 hn).2.2
        simp only [hz, BEq.rfl] at hf
        contradiction
      simp only [ite_eq_right hne]
      exact (hctx.2.2.2.2.2 hn).2.1
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hcells := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx st.ctx
    hact huse hunmap hbounce hpadLen
  have hcells' := ctx_toBytes_eq_cells (rawAllocatorAddrs rawMpl).ctx
    (rawMetaAvailableState st s0.brkStart s0.brk).ctx hact huse hunmap hbounce hpadLen
  have hs : stackFrame s0 224 = memRegion (s0.sp - 224#64) 96 ∗ stackFrame s0 128 :=
    memRegion_split_sub s0.sp 224 96 128
  unfold MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errnoVal
  rw [hcells, hpn, hex, hs, ← hmap]
  refine SepWP.bind_sepPost (raw_meta_initialized_available s0 st.ctx.availMetaAreaCount
    st.ctx.availMetaAreas st.ctx.secret st.ctx.metaAreaHead st.ctx.metaAreaTail
    0#64 st.ctx.availMeta hpages (Nat.dvd_of_mod_eq_zero halign) hfit hpc hrun hsp hcl)
    (F := (((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 920#64) ↦₆₄ st.ctx.brk) ∗ frame ∗
      MallocngLiveAuth γ st.liveMap ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗
      ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗
      ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗
      ProtNoneByteMap (rawMetaAvailableState st s0.brkStart s0.brk).masterDom
        (OwnedProtNoneByte (rawMetaAvailableState st s0.brkStart s0.brk))
        (rawMetaAvailableState st s0.brkStart s0.brk).byteVal ∗
      MappedSet (rawMetaAvailableState st s0.brkStart s0.brk).masterDom
        (OwnedMappedByte (rawMetaAvailableState st s0.brkStart s0.brk)) ∗
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      (((rawAllocatorAddrs rawMpl).libc + 3#64) ↦₈ 0#8) ∗
      ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ memRegion (s0.sp - 224#64) 96)
    (by
      simp only [CtxCells, raw_meta_context_addr, ← raw_meta_libc_resolve, raw_meta_libc_addr,
        rawMetaAvailableState, hinit, hhead, hcount]
      sep_entail) ?_
  intro sf hpcf hrunf hp
  apply SepWP.done hpcf hrunf
  rcases hp with ⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hupF, hclF, hdelta⟩
  refine ⟨⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hupF, hclF, hdelta,
    raw_meta_available_no_orphan hwf hpages hdelta⟩, ?_⟩
  have hwfF : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base
      s0.brkStart sf.brk liveCost peakCost (rawMetaAvailableState st s0.brkStart s0.brk) := by
    rwa [hbrkF]
  dsimp only
  apply Entails.sepExists_right errnoVal
  rw [pure_sepConj_of_true hwfF, hcells', ← hs]
  refine Entails.trans ?_ (by
    apply sepConj_mono_right
    apply sepConj_mono_right
    apply sepConj_mono_right
    exact raw_meta_slow_stack_recover s0)
  rw [raw_meta_zero_slot, ← habs, raw_meta_header_cells, ← hframe]
  simp only [CtxCells, raw_meta_context_addr, ← raw_meta_libc_resolve,
    raw_meta_libc_addr, rawMetaAvailableState,
    hinit, hhead]
  rw [show (4056 : Nat) = 24 + 4032 by rfl, pointsToBytes_replicate_split]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
