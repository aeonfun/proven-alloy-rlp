module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The actual metadata promotion witness is confined to the original
heap's dynamic roots, including arbitrary original permission combinations. -/
theorem raw_meta_upgrade_roots {st : MallocngSt} {s0 sf : State}
    (h : RawMetaUpgrade st s0 sf) :
    HeapRwUpgrade s0.mem sf.mem (dynamicRootRegions st) := by
  obtain ⟨ivs, hup, hsub, _⟩ := h
  intro a hm hr
  rcases hup a hm hr with hold | ⟨r, hmem, hin⟩
  · exact Or.inl hold
  · exact Or.inr ⟨r, hsub r hmem, hin⟩

/-- Preserve a decoder-entry RW cover across a nested metadata allocation.
The updated roots replace retired intervals; earlier successful mallocs
remain accounted for by the incoming cover. -/
theorem raw_meta_history_cover {initial s0 sf : State} {st st' : MallocngSt}
    (hc : HeapRwCover initial.mem s0.mem (dynamicRootRegions st))
    (hu : RawMetaUpgrade st s0 sf)
    (hn : MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions st') s0.mem sf.mem) :
    HeapRwCover initial.mem sf.mem (dynamicRootRegions st') :=
  heapRwCover_post initial.mem s0.mem sf.mem _ _ hc (raw_meta_upgrade_roots hu) hn

/-- The exact one-page promotion bound plus the actual fresh-mapping delta
bounds all newly RW bytes. No absolute bound on initial RW memory is needed. -/
theorem raw_meta_rw_growth {st : MallocngSt} {s0 sf : State} {peakCount : Nat}
    (hu : RawMetaUpgrade st s0 sf)
    (hd : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) s0.mem sf.mem) :
    rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocMetaPlacedByteBound peakCount := by
  obtain ⟨ivs, hup, _, hsum⟩ := hu
  have hb := heap_rwBytes_le_of_delta s0.mem s0.mem sf.mem ivs
    1 (allocMetaPlacedByteBound peakCount) (heapRwCover_refl _ _) hup hd
  omega

/-- Translate proved physical potential and RW growth into a concrete
bound on physical charge across the actual metadata execution. -/
theorem raw_meta_physical_charge {st : MallocngSt} {s0 sf : State} {peakCount : Nat}
    (hu : RawMetaUpgrade st s0 sf)
    (hd : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) s0.mem sf.mem)
    (hp : physPlusRw s0 ≤ physPlusRw sf) :
    s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount := by
  have hrw := raw_meta_rw_growth hu hd
  unfold physPlusRw at hp
  omega

/-- Every normal result of the complete callable metadata proof supplies
both quantitative bounds while retaining its entire spatial result. -/
theorem raw_meta_storage_accounting [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hp : physPlusRw s0 ≤ physPlusRw sf) :
    rawMetaCoreStorage s0 sf st inflight liveCost peakCost peakCount γ tp ⊢
      ⌜rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocMetaPlacedByteBound peakCount ∧
        s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount⌝ ∗
      rawMetaCoreStorage s0 sf st inflight liveCost peakCost peakCount γ tp := by
  unfold rawMetaCoreStorage
  apply Entails.sepExists_elim
  intro st'
  apply Entails.sepExists_elim
  intro m
  apply Entails.pure_left
  rintro h
  apply Entails.pure_right ⟨raw_meta_rw_growth h.2.2.2.2 h.2.2.2.1,
    raw_meta_physical_charge h.2.2.2.2 h.2.2.2.1 hp⟩
  apply Entails.sepExists_right st'
  apply Entails.sepExists_right m
  exact Entails.pure_right h (Entails.refl _)

end CaseStudies.AlloyRlp.Proofs.Raw
