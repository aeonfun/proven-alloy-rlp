module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaFreshRoots
public import VerifiedLibraries.Mallocng.Proofs.LiveUserBandHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The tail header can be extracted and reabsorbed at the original domain,
before the next metadata page or reservation address is known. -/
theorem raw_meta_tail_header
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (ap : BitVec 64) (hne : st.metaAreas ≠ []) :
    let tb := (st.metaAreas.getLast hne).base
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
      ((tb ↦ₛ metaHdrBytes st.ctx.secret 0#64) ∗
        ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal) ∧
    ((tb ↦ₛ metaHdrBytes st.ctx.secret ap) ∗
        ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal) =
      ByteMap st.masterDom (OwnedRwByte st)
        (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
          (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap) else st.byteVal) := by
  dsimp only
  have hma := List.getLast_mem hne
  obtain ⟨_, _, hfit, _, hown⟩ := metaArea_header_ownedRw hwf hma
  have hnextAll : ∀ hne : st.metaAreas ≠ [], (st.metaAreas.getLast hne).next = 0#64 := by
    have h := hwf.metaAreas_wf.2.2
    cases heq : st.metaAreas with
    | nil => intro hn; exact (hn rfl).elim
    | cons hd tl => rw [heq] at h; intro hn; exact (h.2.1 hn).2
  have hnext := hnextAll hne
  have hread : readBytesFromMap st.byteVal (st.metaAreas.getLast hne).base 24 =
      metaHdrBytes st.ctx.secret 0#64 := by
    rw [(hwf.metaAreas_wf.2.1 _ hma).2.2.2, hnext]
    rfl
  have hex := ByteMap_extract_slice hwf.masterDom_wf.1 st.byteVal
    (st.metaAreas.getLast hne).base (n := 24) (by decide)
    (fun a ha => (hown a ha).2) (fun a ha => (hown a ha).1)
  have habs := ByteMap_absorb_slice hwf.masterDom_wf.1
    (keep := fun a => OwnedRwByte st a ∧ ¬ InRegion (st.metaAreas.getLast hne).base 24 a)
    st.byteVal (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap)
    (by rw [metaHdrBytes_length]; decide)
    (fun a ha => (hown a (by rwa [metaHdrBytes_length] at ha)).2)
    (fun a ha h => h.2 (by rwa [metaHdrBytes_length] at ha))
  refine ⟨by rw [hex, hread], ?_⟩
  rw [habs, dite_eq_left hne]
  exact SetSep_congr
    (fun a _ => ⟨fun h => h.elim And.left (fun ha => (hown a (by
      rwa [metaHdrBytes_length] at ha)).1), fun h => by
      by_cases ha : InRegion (st.metaAreas.getLast hne).base 24 a
      · exact Or.inr (by rwa [metaHdrBytes_length])
      · exact Or.inl ⟨h, ha⟩⟩)
    (fun _ _ _ => rfl)

/-- A fixed old-heap frame after extracting only the next pointer that
actual metadata commit updates. It is independent of the new page address. -/
def rawMetaTailFrame (st : MallocngSt) : SepProp :=
  if hne : st.metaAreas ≠ [] then
    let tb := (st.metaAreas.getLast hne).base
    (tb ↦₆₄ st.ctx.secret) ∗ ((tb + 16#64) ↦₃₂ 101#32) ∗
      ((tb + 20#64) ↦₃₂ 0#32) ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion tb 24 a) st.byteVal
  else ByteMap st.masterDom (OwnedRwByte st) st.byteVal

theorem raw_meta_tail_frame
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (ap : BitVec 64) :
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
      (if st.ctx.metaAreaTail = 0#64 then emp else (st.ctx.metaAreaTail + 8#64) ↦₆₄ 0#64) ∗
        rawMetaTailFrame st ∧
    ((if st.ctx.metaAreaTail = 0#64 then emp else (st.ctx.metaAreaTail + 8#64) ↦₆₄ ap) ∗
        rawMetaTailFrame st) =
      ByteMap st.masterDom (OwnedRwByte st)
        (if hne : st.metaAreas ≠ [] then writeBytesToMap st.byteVal
          (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap) else st.byteVal) := by
  by_cases hnil : st.metaAreas = []
  · have ht : st.ctx.metaAreaTail = 0#64 := by
      have h := hwf.metaAreas_wf.2.2
      rw [hnil] at h
      exact h.2
    simp only [rawMetaTailFrame, hnil, ne_eq, not_true_eq_false, dite_false, ht,
      ite_true, emp_sepConj, and_self]
  · have hctx := metaAreas_ctx_eqs (st' := rawMetaAvailableState st brkStart brk)
      hwf rfl rfl rfl rfl rfl
    obtain ⟨ht, _, hn⟩ := hctx.2.2.2.2.2 hnil
    have hne : st.ctx.metaAreaTail ≠ 0#64 := by
      intro hz
      simp only [hz, BEq.rfl] at hn
      contradiction
    obtain ⟨hex, habs⟩ := raw_meta_tail_header hwf ap hnil
    constructor
    · rw [hex, raw_meta_header_cells, ite_eq_right hne]
      simp only [rawMetaTailFrame, dite_eq_left hnil, ht]
      ac_rfl
    · rw [← habs, raw_meta_header_cells, ite_eq_right hne]
      simp only [rawMetaTailFrame, dite_eq_left hnil, ht]
      ac_rfl

end CaseStudies.AlloyRlp.Proofs.Raw
