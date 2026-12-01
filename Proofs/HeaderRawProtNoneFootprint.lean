module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawRwFrame
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPure
public import VerifiedLibraries.Mallocng.Proofs.Accounting
import ProofLib.SepLogic.Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Only these addresses can be owned PROT_NONE bytes of this assertion.
The definition quantifies over matching memories, so readable and RW
assertions need no address-range or non-wrapping side condition. -/
def RawProtNoneIn (P : SepProp) (S : BitVec 64 → Prop) : Prop :=
  ∀ hp : Heap, P.holds hp → ∀ m : Memory, hp.Matches m →
    ∀ a, m.perm a = some Perm.protNone → hp.phys a ≠ none → S a

theorem raw_pn_footprint {P : SepProp} {S : BitVec 64 → Prop}
    (hf : SepProp.FootprintIn P S) : RawProtNoneIn P S := by
  intro hp hh m hm a hpn hne
  exact hf hp hh a (Or.inl hne)

theorem raw_pn_mono {P : SepProp} {S T : BitVec 64 → Prop}
    (hp : RawProtNoneIn P S) (hst : ∀ a, S a → T a) : RawProtNoneIn P T := by
  intro h hh m hm a hn he
  exact hst a (hp h hh m hm a hn he)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Heap.union in
theorem raw_pn_sep {P Q : SepProp} {S : BitVec 64 → Prop}
    (hp : RawProtNoneIn P S) (hq : RawProtNoneIn Q S) : RawProtNoneIn (P ∗ Q) S := by
  intro h hh m hm a hn he
  obtain ⟨h1, h2, hd, rfl, hP, hQ⟩ := SepProp.holds_sepConj_iff.mp hh
  cases h1a : h1.phys a with
  | none =>
    apply hq h2 hQ m (Heap.Matches.of_union_right hd hm) a hn
    simpa [Heap.union, h1a] using he
  | some c => exact hp h1 hP m (Heap.Matches.of_union_left hm) a hn (by simp [h1a])

theorem raw_pn_exists {α : Sort _} {P : α → SepProp} {S : BitVec 64 → Prop}
    (h : ∀ x, RawProtNoneIn (P x) S) : RawProtNoneIn (sepExists P) S := by
  intro hp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hh
  exact h x hp hx

theorem raw_pn_pure {φ : Prop} {S : BitVec 64 → Prop} : RawProtNoneIn ⌜φ⌝ S :=
  raw_pn_footprint SepProp.FootprintIn.pure

theorem raw_pn_pure_sep {φ : Prop} {P : SepProp} {S : BitVec 64 → Prop}
    (h : φ → RawProtNoneIn P S) : RawProtNoneIn (⌜φ⌝ ∗ P) S := by
  intro hp hh
  obtain ⟨hφ, hP⟩ := SepProp.holds_pure_sepConj hh
  exact h hφ hp hP

set_option allowUnsafeReducibility true in
attribute [local semireducible] regionHeap Heap.Matches in
theorem raw_pn_block {P : SepProp} {b : BitVec 64} {n : Nat} {φ : Memory → Prop}
    {S : BitVec 64 → Prop} (hb : IsBlock P b n φ) : RawProtNoneIn P S := by
  intro hp hh m hm a hpn hne
  obtain ⟨m', _, rfl⟩ := (hb.iff hp).mp hh
  by_cases ha : InRegion b n a
  · have hf := (hm.1 a (.rw (m'.read8 a)) (by simp [regionHeap, ha])).2.1
    rw [hpn] at hf
    cases hf
  · simp [regionHeap, ha] at hne

set_option allowUnsafeReducibility true in
attribute [local semireducible] Heap.singletonRO Heap.Matches in
theorem raw_pn_ro8 (b : BitVec 64) (v : BitVec 8) {S : BitVec 64 → Prop} :
    RawProtNoneIn (pointsTo8RO b v) S := by
  intro hp hh m hm a hpn hne
  have he := holds_pointsTo8RO_iff.mp hh
  subst hp
  by_cases ha : a = b
  · have hf := (hm.1 a (.ro v) (by simp [Heap.singletonRO, ha])).2.1
    simp [hpn, Perm.protNone] at hf
  · simp [Heap.singletonRO, ha] at hne

theorem raw_pn_roBytes (b : BitVec 64) (bs : List (BitVec 8))
    {S : BitVec 64 → Prop} : RawProtNoneIn (pointsToBytesRO b bs) S := by
  induction bs generalizing b with
  | nil =>
    simp only [pointsToBytesRO_nil]
    exact raw_pn_footprint SepProp.FootprintIn.emp
  | cons v vs ih =>
    rw [pointsToBytesRO_cons]
    exact raw_pn_sep (raw_pn_ro8 b v) (ih (b + 1#64))

theorem raw_pn_words (b : BitVec 64) (ws : List (BitVec 64))
    {S : BitVec 64 → Prop} : RawProtNoneIn (pointsToWords64 b ws) S := by
  induction ws generalizing b with
  | nil =>
    simp only [pointsToWords64_nil]
    exact raw_pn_footprint SepProp.FootprintIn.emp
  | cons v vs ih =>
    rw [pointsToWords64_cons]
    exact raw_pn_sep (raw_pn_block (IsBlock.pointsTo64 b v)) (ih (b + 8#64))

theorem raw_pn_auxv (γ : GhostName) (p : BitVec 64) (snap : Option MallocngAuxvSnap)
    {S : BitVec 64 → Prop} : RawProtNoneIn (MallocngAuxvState γ p snap) S := by
  unfold MallocngAuxvState
  refine raw_pn_sep (P := ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap p snap))
    (S := S) (raw_pn_footprint (SepProp.FootprintIn.ghostMapAuth _ _)) ?_
  cases snap with
  | none =>
    unfold MallocngAuxvAt
    apply raw_pn_exists; intro pre
    apply raw_pn_exists; intro suf
    apply raw_pn_exists; intro rand
    apply raw_pn_exists; intro nullVal
    apply raw_pn_exists; intro sec
    exact raw_pn_sep raw_pn_pure
      (raw_pn_sep (raw_pn_words _ _) (raw_pn_block (IsBlock.pointsToBytes _ _)))
  | some snap =>
    rcases snap with ⟨pre, rand, suf, nullVal, sec⟩
    exact raw_pn_sep raw_pn_pure
      (raw_pn_sep (raw_pn_words _ _) (raw_pn_block (IsBlock.pointsTo64 _ _)))

/-- Concrete heap ownership confines every PROT_NONE byte to the exact
dynamic interval list. Static runtime, tables, TLS and auxv are readable. -/
theorem raw_pn_allocator (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart brk : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :
    RawProtNoneIn (VerifiedLibraries.Mallocng.Proofs.mallocngIface.MallocngHeap
      γ A tp brkStart brk b ivs) (MallocngInIntervals ivs) := by
  change RawProtNoneIn (MallocngHeapImpl γ A tp brkStart brk b ivs) _
  rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
  apply raw_pn_sep
  · apply raw_pn_sep
    · unfold MallocngRoTablesA MallocngRoTablesAt
      exact raw_pn_sep (raw_pn_roBytes _ _) (raw_pn_sep (raw_pn_roBytes _ _)
        (raw_pn_sep (raw_pn_roBytes _ _) (raw_pn_sep (raw_pn_roBytes _ _) (raw_pn_roBytes _ _))))
    · apply raw_pn_exists; intro st
      apply raw_pn_pure_sep; intro hc
      unfold MallocngCoreStA MallocngCoreStInflightA
      apply raw_pn_pure_sep; intro hwf
      refine raw_pn_sep (P := MallocngLiveAuth γ st.liveMap) (S := MallocngInIntervals ivs)
        (raw_pn_footprint (footprintIn_mallocngLiveAuth _ _)) ?_
      refine raw_pn_sep ?_ ?_
      · exact raw_pn_block (IsBlock.pointsToBytes _ _)
      refine raw_pn_sep ?_ ?_
      · exact raw_pn_block (IsBlock.pointsTo32 _ _)
      refine raw_pn_sep ?_ ?_
      · exact raw_pn_block (IsBlock.pointsTo32 _ _)
      refine raw_pn_sep ?_ ?_
      · exact raw_pn_block (IsBlock.pointsTo32 _ _)
      refine raw_pn_sep ?_ ?_
      · exact raw_pn_block (IsBlock.pointsTo64 _ _)
      refine raw_pn_sep ?_ ?_
      · exact raw_pn_auxv _ _ _
      have hcover : ∀ a, a ∈ st.masterDom → MallocngInIntervals ivs a := by
        intro a ha
        obtain ⟨iv, hiv, hin⟩ := hwf.masterDom_wf.2.2 a ha
        exact ⟨iv, hc.2.2.1 ▸ hiv, hin⟩
      exact raw_pn_sep
        (raw_pn_mono (raw_pn_footprint (ByteMap_footprintIn _ _ _)) hcover)
        (raw_pn_sep
          (raw_pn_mono (raw_pn_footprint (ProtNoneByteMap_footprintIn _ _ _)) hcover)
          (raw_pn_mono (raw_pn_footprint (MappedSet_footprintIn _ _)) hcover))
  · unfold MallocngRuntime
    exact raw_pn_sep (raw_pn_exists fun _ => raw_pn_block (IsBlock.pointsTo32 _ _))
      (raw_pn_sep (raw_pn_block (IsBlock.pointsTo8 _ _)) (raw_pn_block (IsBlock.pointsTo64 _ _)))

theorem raw_pn_sepAll (ps : List SepProp) {S : BitVec 64 → Prop}
    (h : ∀ p ∈ ps, RawProtNoneIn p S) : RawProtNoneIn (sepAll ps) S := by
  induction ps with
  | nil => exact raw_pn_footprint SepProp.FootprintIn.emp
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (by simp)
    | cons q qs =>
      exact raw_pn_sep (h p (by simp)) (ih (by intro r hr; exact h r (List.mem_cons_of_mem p hr)))

theorem raw_pn_libraryData (mpl : MultiPlacement) {S : BitVec 64 → Prop} :
    RawProtNoneIn (tierCHeapLibraryData mpl) S := by
  unfold tierCHeapLibraryData
  apply raw_pn_sepAll
  intro p hp
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
  split
  · exact raw_pn_roBytes _ _
  · exact raw_pn_block (IsBlock.pointsToBytes _ _)

/-- The complete reviewed raw precondition owns PROT_NONE memory only in
the allocator's entry dynamic intervals, for every input and caller frame. -/
theorem raw_pn_pre (mpl : MultiPlacement) (ctx : HeapContext)
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State) :
    RawProtNoneIn ((rawSpec mpl
      {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      bytes initial (decodeRawResult bytes)).pre m s0)
      (MallocngInIntervals ctx.dynamicIvs) := by
  unfold rawSpec tierCHeapCallSpec
  dsimp only
  refine raw_pn_sep raw_pn_pure ?_
  refine raw_pn_sep ?_ ?_
  · exact raw_pn_sep (raw_pn_roBytes _ _) (raw_pn_block (IsBlock.pointsToBytes _ _))
  refine raw_pn_sep (raw_pn_block (IsBlock.memRegion _ _)) ?_
  refine raw_pn_sep (raw_pn_libraryData mpl) ?_
  unfold MallocngEnv
  exact raw_pn_sep raw_pn_pure (raw_pn_allocator _ _ _ _ _ _ _)

end CaseStudies.AlloyRlp.Proofs.Raw
