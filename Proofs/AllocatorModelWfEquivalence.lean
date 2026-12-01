module

public import CaseStudies.AlloyRlp.Proofs.AllocatorModelInvariantEquivalence
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
attribute [local simp] CaseStudies.AlloyRlp.Proofs.allocator_unpack64_eq CaseStudies.AlloyRlp.Proofs.allocator_unpack32_eq

@[simp] theorem CtxFields.fromUpstream_update_seq (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) (v : BitVec 8) :
    { fromUpstream x with seq := v } = fromUpstream { x with seq := v } := rfl


@[simp] theorem mapCons_getLast {α β : Type} (f : α → β) (x : α) (xs : List α)
    (h : f x :: xs.map f ≠ []) :
    (f x :: xs.map f).getLast h = f ((x :: xs).getLast (by simp)) := by
  exact List.getLast_map (f := f) (l := x :: xs) (by simp)

@[simp] theorem mapCons_getElem {α β : Type} (f : α → β) (x : α) (xs : List α)
    (i : Nat) (h : i < (f x :: xs.map f).length) :
    (f x :: xs.map f)[i]'h = f ((x :: xs)[i]'(by simpa using h)) := by
  exact List.getElem_map (f := f) (l := x :: xs) (i := i)

@[simp] theorem MallocngWFInflight_upstream (inflight : Nat) (base brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    MallocngWFInflight inflight base brkStart brk liveCost peakCost (MallocngSt.fromUpstream st) ↔
      VerifiedLibraries.Mallocng.Proofs.MallocngWFInflight inflight base brkStart brk liveCost peakCost st := by
  constructor
  · intro h
    constructor
    · simpa [List.map_map, Function.comp_def] using h.base_wf
    · simpa [List.map_map, Function.comp_def] using h.brk_bounds
    · simpa [List.map_map, Function.comp_def] using h.ctx_lens
    · simpa [List.map_map, Function.comp_def] using h.initDone_wf
    · have heq (v : BitVec 8) :
        ({ emptyCtxFields with seq := v }) =
          CtxFields.fromUpstream ({ VerifiedLibraries.Mallocng.Proofs.emptyCtxFields with seq := v }) := rfl
      simpa only [MallocngSt.fromUpstream_ctx, MallocngSt.fromUpstream_metaAreas, MallocngSt.fromUpstream_mmapMetaAreas, MallocngSt.fromUpstream_guardPages, MallocngSt.fromUpstream_mmapGuardPages, MallocngSt.fromUpstream_availMetaPages, MallocngSt.fromUpstream_freeMetas, MallocngSt.fromUpstream_bumpMetas, MallocngSt.fromUpstream_reservedMetas, MallocngSt.fromUpstream_groups, MallocngSt.fromUpstream_masterDom,
        CtxFields.fromUpstream_initDone, CtxFields.fromUpstream_seq,
        heq, CtxFields.fromUpstream_inj, List.map_eq_nil_iff] using h.initZero_wf
    · simpa [List.map_map, Function.comp_def] using h.bounces_wf
    · simpa [List.filter_map, List.map_map, GroupDesc.cnt, VerifiedLibraries.Mallocng.Proofs.GroupDesc.cnt, Function.comp_def] using h.usage_wf
    · simpa [List.map_map, Function.comp_def] using h.brk_mode_wf
    · cases hm : st.metaAreas <;> simpa [hm, List.map_map, Function.comp_def, forall_prop_of_true (p := True) True.intro] using h.metaAreas_wf
    · simpa [List.map_map, Function.comp_def] using h.guard_avail_wf
    · simpa [List.map_map, Function.comp_def] using h.inflight_wf
    · simpa [List.map_map, Function.comp_def] using h.free_bump_metas_wf
    · simpa [List.map_map, Function.comp_def] using h.groups_nodup
    · simpa [List.map_map, Function.comp_def] using h.groups_wf
    · simpa [List.map_map, Function.comp_def] using h.regions_disjoint
    · simpa [List.map_map, Function.comp_def] using h.active_wf
    · simpa [List.map_map, Function.comp_def] using h.liveMap_wf
    · simpa [List.map_map, Function.comp_def] using h.live_le_peak
    · simpa [List.map_map, Function.comp_def] using h.effCost_le_live
    · simpa [List.map_map, Function.comp_def] using h.meta_pages_bound
    · simpa [List.map_map, Function.comp_def] using h.empty_groups_bound
    · simpa [List.map_map, Function.comp_def] using h.masterDom_wf
  · intro h
    constructor
    · simpa [List.map_map, Function.comp_def] using h.base_wf
    · simpa [List.map_map, Function.comp_def] using h.brk_bounds
    · simpa [List.map_map, Function.comp_def] using h.ctx_lens
    · simpa [List.map_map, Function.comp_def] using h.initDone_wf
    · have heq (v : BitVec 8) :
        ({ emptyCtxFields with seq := v }) =
          CtxFields.fromUpstream ({ VerifiedLibraries.Mallocng.Proofs.emptyCtxFields with seq := v }) := rfl
      simpa only [MallocngSt.fromUpstream_ctx, MallocngSt.fromUpstream_metaAreas, MallocngSt.fromUpstream_mmapMetaAreas, MallocngSt.fromUpstream_guardPages, MallocngSt.fromUpstream_mmapGuardPages, MallocngSt.fromUpstream_availMetaPages, MallocngSt.fromUpstream_freeMetas, MallocngSt.fromUpstream_bumpMetas, MallocngSt.fromUpstream_reservedMetas, MallocngSt.fromUpstream_groups, MallocngSt.fromUpstream_masterDom,
        CtxFields.fromUpstream_initDone, CtxFields.fromUpstream_seq,
        heq, CtxFields.fromUpstream_inj, List.map_eq_nil_iff] using h.initZero_wf
    · simpa [List.map_map, Function.comp_def] using h.bounces_wf
    · simpa [List.filter_map, List.map_map, GroupDesc.cnt, VerifiedLibraries.Mallocng.Proofs.GroupDesc.cnt, Function.comp_def] using h.usage_wf
    · simpa [List.map_map, Function.comp_def] using h.brk_mode_wf
    · cases hm : st.metaAreas <;> simpa [hm, List.map_map, Function.comp_def, forall_prop_of_true (p := True) True.intro] using h.metaAreas_wf
    · simpa [List.map_map, Function.comp_def] using h.guard_avail_wf
    · simpa [List.map_map, Function.comp_def] using h.inflight_wf
    · simpa [List.map_map, Function.comp_def] using h.free_bump_metas_wf
    · simpa [List.map_map, Function.comp_def] using h.groups_nodup
    · simpa [List.map_map, Function.comp_def] using h.groups_wf
    · simpa [List.map_map, Function.comp_def] using h.regions_disjoint
    · simpa [List.map_map, Function.comp_def] using h.active_wf
    · simpa [List.map_map, Function.comp_def] using h.liveMap_wf
    · simpa [List.map_map, Function.comp_def] using h.live_le_peak
    · simpa [List.map_map, Function.comp_def] using h.effCost_le_live
    · simpa [List.map_map, Function.comp_def] using h.meta_pages_bound
    · simpa [List.map_map, Function.comp_def] using h.empty_groups_bound
    · simpa [List.map_map, Function.comp_def] using h.masterDom_wf

end CaseStudies.AlloyRlp.AllocatorModel
