module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaEnabledSealed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The pure metadata result used by the actual malloc caller, with the
same slot, state, metadata-count and existing-group byte facts as upstream
AllocMetaFullPost. Mapping and spatial results remain in the execution
lemmas; this record introduces no caller assumption. -/
structure RawMetaCallerFields (st st' : MallocngSt) (m : BitVec 64) (peakCount : Nat) : Prop where
  slotBounds : m ≠ 0#64 ∧ 4096 ≤ m.toNat ∧ m.toNat % 8 = 0 ∧
    m.toNat + 40 ≤ 2^48 ∧ m ∉ st.reservedMetas
  reserved : st'.reservedMetas = m :: st.reservedMetas
  groups : st'.groups = st.groups
  activeLists : st'.activeLists = st.activeLists
  liveMap : st'.liveMap = st.liveMap
  liveCount : totalLiveCount st' = totalLiveCount st
  metaAreas : st'.metaAreas.length ≤ max st.metaAreas.length (1 + (88 + 8 * peakCount) / 101)
  active : st'.ctx.active = st.ctx.active
  usage : st'.ctx.usageByClass = st.ctx.usageByClass
  unmap : st'.ctx.unmapSeq = st.ctx.unmapSeq
  bounces : st'.ctx.bounces = st.ctx.bounces
  seq : st'.ctx.seq = st.ctx.seq
  groupBytes : ∀ g ∈ st.groups, ∀ a : BitVec 64,
    (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) → st'.byteVal a = st.byteVal a

theorem raw_meta_fast_caller_fields {st st' : MallocngSt} {m : BitVec 64}
    (peakCount : Nat) (hf : RawMetaFastFields st st' m) :
    RawMetaCallerFields st st' m peakCount :=
  ⟨hf.slotBounds, hf.reserved, hf.groups, hf.activeLists, hf.liveMap, hf.liveCount,
    by rw [hf.metaAreas]; exact Nat.le_max_left _ _,
    hf.active, hf.usage, hf.unmap, hf.bounces, hf.seq, hf.groupBytes⟩

/-- Every pure caller field for activation of an existing reserved page
follows from the original invariant and the proved transition. -/
theorem raw_meta_available_caller_fields
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost peakCount : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hpages : st.ctx.availMetaAreaCount ≠ 0#64) (hcount : totalLiveCount st ≤ peakCount) :
    RawMetaCallerFields st (rawMetaAvailableState st brkStart brk)
      (st.ctx.availMetaAreas + 24#64) peakCount := by
  obtain ⟨_, hslot, _, hgroups, _, _, _, _⟩ :=
    slowPathA_trans hwf hInflight hinit hfree hbump hpages
  exact ⟨hslot, rfl, rfl, rfl, rfl, rfl,
    appendMetaArea_len_le_max st.ctx.availMetaAreas hwf hInflight hfree hbump hcount,
    rfl, rfl, rfl, rfl, rfl, hgroups⟩

/-- Pure malloc-caller fields for an arbitrary initialized fresh metadata
reservation, including arbitrary nonempty metadata chains and unused tails. -/
theorem raw_meta_reserve_caller_fields
    {inflight : Nat} {base brkStart brk mb : BitVec 64} {liveCost peakCost peakCount : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hpages : st.ctx.availMetaAreaCount = 0#64) (hdisabled : st.ctx.brk = -1#64)
    (hcount : totalLiveCount st ≤ peakCount)
    (hmb : mb ≠ 0#64) (halign : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) :
    RawMetaCallerFields st (rawMetaReserveState st mb) (mb + 4096#64 + 24#64) peakCount := by
  obtain ⟨hslot, _, hgroups, _, _, _, _, _⟩ :=
    slowPathC_trans hwf hInflight hinit hfree hbump hpages hdisabled mb hmb halign hfit hdisj
  exact ⟨hslot, rfl, rfl, rfl, rfl, rfl,
    appendMetaArea_len_le_max (mb + 4096#64) hwf hInflight hfree hbump hcount,
    rfl, rfl, rfl, rfl, rfl, hgroups⟩

/-- Pure caller fields for accepted ordinary brk growth. The growth fit
and disjointness are supplied by the actual accepted SVC in execution. -/
theorem raw_meta_brk_caller_fields
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost peakCount : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (henabled : st.ctx.brk ≠ -1#64) (hcount : totalLiveCount st ≤ peakCount)
    (hfit : (brk + 4096#64).toNat ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 brk 4096) :
    RawMetaCallerFields st (rawMetaBrkState st brk) (brk + 24#64) peakCount := by
  obtain ⟨_, hslot, _, hgroups, _, _, _, _, _⟩ :=
    slowPathB2_trans hwf hInflight hinit hfree hbump henabled hfit hdisj
  exact ⟨hslot, rfl, rfl, rfl, rfl, rfl,
    appendMetaArea_len_le_max brk hwf hInflight hfree hbump hcount,
    rfl, rfl, rfl, rfl, rfl, hgroups⟩

/-- The first accepted brk allocation supplies the same complete caller
fields, despite lazy initialization and the initially empty metadata chain. -/
theorem raw_meta_lazy_brk_caller_fields
    {inflight : Nat} {base brkStart brk sec : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hfit : (brkStart + 8192#64).toNat ≤ 2^48) (peakCount : Nat) :
    RawMetaCallerFields st (rawLazyBrkState st brkStart sec)
      (brkStart + 4096#64 + 24#64) peakCount := by
  obtain ⟨_, hslot, _, hgroups, _, _, _, _, _⟩ :=
    slowPathB1_trans hwf hInflight hzero sec hfit
  exact ⟨hslot, rfl, rfl, rfl, rfl, rfl,
    by simp only [rawLazyBrkState, List.length_cons, List.length_nil]; omega,
    rfl, rfl, rfl, rfl, rfl, hgroups⟩

/-- Lazy mmap fallback also supplies the complete slot/state/count/byte
fields from original init-zero WF and the actual returned range bounds. -/
theorem raw_meta_lazy_mmap_caller_fields
    {inflight : Nat} {base brkStart brk mb sec : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hzero : st.ctx.initDone = 0#32)
    (hmb : mb ≠ 0#64) (halign : 4096 ∣ mb.toNat) (hfit : mb.toNat + 8192 ≤ 2^48)
    (peakCount : Nat) :
    RawMetaCallerFields st (rawLazyMmapState st mb sec)
      (mb + 4096#64 + 24#64) peakCount := by
  obtain ⟨hctx0, hma, _, hguard, _, havail, _, _, _, hgroups, _, _⟩ :=
    hwf.initZero_wf hzero
  obtain ⟨hwfFail, hf, hb, _, _, _, _⟩ := lazyInit_brkFail_wf (sec := sec) hwf hzero
  have hroots : dynamicRootRegions st = [] := by
    simp only [dynamicRootRegions, hma, hguard, havail, hgroups, List.map_nil,
      List.filter_nil, List.append_nil]
  obtain ⟨hslot, _, _, _, _, _, _, _⟩ := slowPathC_trans hwfFail hInflight rfl hf hb
    rfl rfl mb hmb halign (by simpa only [emptyCtxFields, BitVec.toNat_ofNat] using hfit) (by
      intro r hr
      change r ∈ dynamicRootRegions st at hr
      rw [hroots] at hr
      cases hr)
  refine ⟨hslot, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [rawLazyMmapState, List.length_cons, List.length_nil]
    omega
  · change emptyCtxFields.active = st.ctx.active
    rw [hctx0]
  · change emptyCtxFields.usageByClass = st.ctx.usageByClass
    rw [hctx0]
  · change emptyCtxFields.unmapSeq = st.ctx.unmapSeq
    rw [hctx0]
  · change emptyCtxFields.bounces = st.ctx.bounces
    rw [hctx0]
  · intro g hg
    rw [hgroups] at hg
    cases hg

end CaseStudies.AlloyRlp.Proofs.Raw
