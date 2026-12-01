module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocJoin

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Large-group zeroed user bytes follow from the fresh mapped allocation,
including an arbitrary address within the unique claimed slot. -/
theorem raw_malloc_large_slot_zero {st : MallocngSt} {m mb : BitVec 64} {len : Nat}
    (hLenPos : 4096 ≤ len) (hLenMod : len % 4096 = 0) (hMbBound : mb.toNat + len ≤ 2^48) :
    let g := mkLargeGroup m mb len
    g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart 0) g.stride a →
      (mkLargeGroupSt st m mb len).byteVal a = 0#8 := by
  intro g _ a ha
  have hMapPos : 0 < len / 4096 := by omega
  have hSt0 : (g.slotStart 0).toNat = mb.toNat + 16 := by
    dsimp only [g, mkLargeGroup, GroupDesc.slotStart, GroupDesc.storage]
    simp only [Nat.zero_mul, BitVec.add_zero]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hStr : g.stride = len - 16 := by
    dsimp only [g, mkLargeGroup, GroupDesc.stride]
    simp only [beq_self_eq_true, decide_eq_true hMapPos, Bool.and_self, ↓reduceIte]
    omega
  have haN := (inRegion_iff_toNat (base := g.slotStart 0) (n := g.stride) (by omega) a).mp ha
  let k := a.toNat - mb.toNat
  have haEq : a = mb + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [haEq]
  exact mkLargeGroup_slot_zero hLenPos hMbBound (by omega) (by omega)

/-- Every pure join obligation follows from the original allocator count
invariant and the actual retained mmap/metadata/group execution history. -/
theorem raw_malloc_large_join_fields [RlpRawPlaced]
    {entry sm sc sa sf : State} {st st' : MallocngSt} {m mb req : BitVec 64}
    {bud : MallocngBudget}
    (hCount : MallocngCountIvsWF bud (dynamicRootRegions st) st)
    (h : RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req bud.peakCount)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize) :
    let len := pageAlignUp (req.toNat + 20)
    let st2 := mkLargeGroupSt st' m mb len
    let bf := mallocngAllocBudget true req.toNat bud
    st2.reservedMetas = [] ∧ totalLiveCount st2 = totalLiveCount st ∧
    st2.metaAreas.length ≤ 1 + (88 + 8 * bf.peakCount) / 101 ∧
    Cost.GroupsGrpBound (bf.peakCount + 6) st2.groups ∧
    MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st2) entry.mem sf.mem ∧
    MallocngMappedDelta 16 (MallocngTightStepBound req.toNat bud.peakCount) entry.mem sf.mem ∧
    ((mkLargeGroup m mb len).isMmapped = true → ∀ a : BitVec 64,
      InRegion ((mkLargeGroup m mb len).slotStart 0) (mkLargeGroup m mb len).stride a →
        st2.byteVal a = 0#8) := by
  intro len st2 bf
  have hcnt : totalLiveCount st2 = totalLiveCount st' := by
    simp [st2, totalLiveCount, mkLargeGroupSt, mkLargeGroup, slotLiveCount]
  have hseq : totalLiveCount (updateSeqSt st) = totalLiveCount st := raw_malloc_seq_count st
  have hmetaseq : (updateSeqSt st).metaAreas = st.metaAreas := by
    unfold updateSeqSt; split <;> rfl
  have hgroupseq : (updateSeqSt st).groups = st.groups := by
    unfold updateSeqSt; split <;> rfl
  have hmeta0 := mallocngMetaCountInv_holds bud (dynamicRootRegions st) st hCount
  have hpeak : bud.peakCount ≤ bf.peakCount := by dsimp [bf, mallocngAllocBudget]; omega
  have hdiv : (88 + 8 * bud.peakCount) / 101 ≤ (88 + 8 * bf.peakCount) / 101 :=
    Nat.div_le_div_right (by omega)
  have hmeta : st2.metaAreas.length ≤ 1 + (88 + 8 * bf.peakCount) / 101 := by
    have hh := h.caller.metaAreas
    rw [hmetaseq] at hh
    change st'.metaAreas.length ≤ _
    omega
  have hgrp : Cost.GroupsGrpBound (bf.peakCount + 6) st2.groups := by
    have hg0 := hCount.2.2.2.2.2.mono (V := bf.peakCount + 6) (by omega)
    have he : st'.groups = st.groups := h.caller.groups.trans hgroupseq
    dsimp only [st2, mkLargeGroupSt]
    exact Cost.GroupsGrpBound.cons (he ▸ hg0) fun _ hs => absurd hs (by dsimp only [mkLargeGroup]; decide)
  obtain ⟨_, _, _, hlo, hmod, _, hlenhi, _, _, _, _, _, _⟩ :=
    large_mmap_len_bounds (peakCount := bud.peakCount) hlarge hmax
  have hd := raw_malloc_large_history_delta h
  have hsum : len + allocMetaPlacedByteBound bud.peakCount ≤
      MallocngTightStepBound req.toNat bud.peakCount := by
    rw [MallocngTightStepBound_eq]
    have hb : len + allocMetaPlacedByteBound bud.peakCount ≤
      req.toNat + 4115 + (180224 + 325 * bud.peakCount) := Nat.add_le_add_right hlenhi _
    exact Nat.le_trans hb (Nat.le_max_right _ _)
  refine ⟨rfl, hcnt.trans (h.caller.liveCount.trans hseq), hmeta, hgrp,
    raw_malloc_large_history_no_orphan h hlarge hmax,
    MallocngMappedDelta.mono (by decide) hsum hd, ?_⟩
  exact raw_malloc_large_slot_zero hlo hmod h.mapping.2.2.2.2.1

end CaseStudies.AlloyRlp.Proofs.Raw
