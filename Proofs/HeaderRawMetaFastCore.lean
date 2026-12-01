module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaLinkedCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact caller-visible properties of every metadata fast transition. -/
structure RawMetaFastFields (st st' : MallocngSt) (m : BitVec 64) : Prop where
  slotBounds : m ≠ 0#64 ∧ 4096 ≤ m.toNat ∧ m.toNat % 8 = 0 ∧
    m.toNat + 40 ≤ 2^48 ∧ m ∉ st.reservedMetas
  reserved : st'.reservedMetas = m :: st.reservedMetas
  groups : st'.groups = st.groups
  activeLists : st'.activeLists = st.activeLists
  liveMap : st'.liveMap = st.liveMap
  liveCount : totalLiveCount st' = totalLiveCount st
  metaAreas : st'.metaAreas = st.metaAreas
  active : st'.ctx.active = st.ctx.active
  usage : st'.ctx.usageByClass = st.ctx.usageByClass
  unmap : st'.ctx.unmapSeq = st.ctx.unmapSeq
  bounces : st'.ctx.bounces = st.ctx.bounces
  seq : st'.ctx.seq = st.ctx.seq
  roots : dynamicRootRegions st' = dynamicRootRegions st
  groupBytes : ∀ g ∈ st.groups, ∀ a : BitVec 64,
    (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) → st'.byteVal a = st.byteVal a

def rawMetaFastCoreStable [RlpRawPlaced] (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

def rawMetaFastCoreStorage [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64) (sf : State) : SepProp :=
  ∃∗ st' : MallocngSt, ∃∗ m : BitVec 64,
    ⌜sf.readReg64 .x0 = m ∧ RawMetaFastFields st st' m ∧
      MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st') s0.mem sf.mem ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem⌝ ∗
    (m ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) s0.brkStart sf.brk
      liveCost peakCost st' ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224

/-- Package an exact fast-state transition without discarding its original
core, caller frame, physical accounting or no-orphan mapping law. -/
theorem raw_meta_fast_core_pack [RlpRawPlaced] {s0 : State} {st st' : MallocngSt}
    {inflight liveCost peakCost : Nat} {γ : GhostName} {tp m : BitVec 64} {pre : SepProp}
    (hf : RawMetaFastFields st st' m)
    (h : SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0 pre
      (sepPostState (fun sf => sf.readReg64 .x0 = m ∧ rawMetaFastCoreStable s0 sf)
        (fun sf => (m ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) s0.brkStart sf.brk
            liveCost peakCost st' ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224))) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0 pre
      (sepPostState (rawMetaFastCoreStable s0)
        (rawMetaFastCoreStorage s0 st inflight liveCost peakCost γ tp)) := by
  refine SepWP.mono h ?_
  intro sf Q _ _ ⟨⟨hx0, hp⟩, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  apply Entails.sepExists_right st'
  apply Entails.sepExists_right m
  have hno : MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st')
      s0.mem sf.mem := by
    intro a hm hs
    rw [hf.roots]
    rcases hs with hfalse | hin
    · rw [hp.2.2.2.2.1] at hm
      rw [hfalse] at hm
      contradiction
    · exact hin
  have hdelta : MallocngMappedDelta 0 0 s0.mem sf.mem :=
    ⟨[], Nat.zero_le _, Nat.zero_le _, fun a hm => Or.inl (by rwa [hp.2.2.2.2.1] at hm)⟩
  exact Entails.pure_right ⟨hx0, hf, hno, hdelta⟩ (Entails.refl _)

/-- All metadata fast paths over the actual extracted program, with local
slot/list ownership derived from the original core, the updated core fully
resealed, and no OOM outcome. The local fast-path guard selects this internal
allocator result; it is not a decoder input or public theorem premise. -/
theorem raw_meta_fast_core_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (tp : BitVec 64)
    (hfast : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk
          liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224)
      (sepPostState (rawMetaFastCoreStable s0)
        (rawMetaFastCoreStorage s0 st inflight liveCost peakCost γ tp)) := by
  have hpre : (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk
        liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) ⊢
      ⌜MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base s0.brkStart s0.brk liveCost peakCost st⌝ ∗
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk
        liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun hwf =>
      Entails.pure_right hwf (Entails.pure_right hwf (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  cases hfree : st.freeMetas with
  | nil =>
    have hc : st.ctx.availMetaCount ≠ 0#64 := hfast.elim (fun h => (h hfree).elim) id
    obtain ⟨hprops, _, _, _, _⟩ := fastPath2_bump_trans hwf hfree hc
    exact raw_meta_fast_core_pack (st' := rawMetaBumpState st)
      ⟨hprops, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
      (raw_meta_bump_core_return s0 st inflight liveCost peakCost γ tp hfree hc hpc hrun hsp hcl)
  | cons fm0 rest =>
    cases rest with
    | nil =>
      obtain ⟨_, hprops, _, hgroup, _, _, _⟩ := fastPath1_singleton_trans hwf hfree
      exact raw_meta_fast_core_pack (st' := rawMetaSingletonState st fm0.ptr)
        ⟨hprops, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgroup⟩
        (raw_meta_singleton_core_return s0 st inflight liveCost peakCost γ tp fm0 hfree hpc hrun hsp hcl)
    | cons fm1 rest =>
      cases rest with
      | nil =>
        obtain ⟨_, hprops, _, _, hgroup, _, _, _, _⟩ := fastPath1_pair_trans hwf hfree
        exact raw_meta_fast_core_pack (st' := rawMetaPairState st fm0 fm1)
          ⟨hprops, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgroup⟩
          (raw_meta_pair_core_return s0 st inflight liveCost peakCost γ tp fm0 fm1 hfree hpc hrun hsp hcl)
      | cons fm2 tail =>
        let mid := (fm2 :: tail).dropLast
        let last := (fm2 :: tail).getLast nofun
        have hf : st.freeMetas = fm0 :: fm1 :: (mid ++ [last]) := by
          rw [hfree]
          exact congrArg (fm0 :: fm1 :: ·) (List.dropLast_concat_getLast (l := fm2 :: tail) nofun).symm
        obtain ⟨_, hprops, _, _, _, hgroup, _, _, _, _⟩ := fastPath1_ge3_trans hwf hf
        exact raw_meta_fast_core_pack (st' := rawMetaLinkedState st fm0 fm1 last mid)
          ⟨hprops, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgroup⟩
          (raw_meta_linked_core_return s0 st inflight liveCost peakCost γ tp fm0 fm1 last mid hf
            hpc hrun hsp hcl)

end CaseStudies.AlloyRlp.Proofs.Raw
