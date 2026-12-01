module

public import CaseStudies.AlloyRlp.Proofs.HeapPhysical
public import ProofLib.SepLogic.Model
public import VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all ProofLib.SepLogic.Defs
import all Arm64.Trusted.Spec.SepLogic

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Only inaccessible physical cells are relevant to permission promotion.
This footprint excludes static RW globals, RO tables and zero-footprint tokens. -/
def HeapPnIn (P : SepProp) (S : BitVec 64 → Prop) : Prop :=
  ∀ h, P.holds h → ∀ a c, h.phys a = some c →
    ((∃ b, c = .protNone b) ∨ c = .protNoneLazy) → S a

namespace HeapPnIn
variable {P Q : SepProp} {S : BitVec 64 → Prop}

theorem emp : HeapPnIn emp S := by
  intro h hh a c hc _
  rw [SepProp.holds_emp_iff] at hh
  subst h
  simp [Heap.empty] at hc

theorem pure (φ : Prop) : HeapPnIn ⌜φ⌝ S := by
  intro h hh a c hc _
  rw [SepProp.holds_pure_iff] at hh
  rcases hh with ⟨rfl, _⟩
  simp [Heap.empty] at hc

theorem sepConj (hP : HeapPnIn P S) (hQ : HeapPnIn Q S) : HeapPnIn (P ∗ Q) S := by
  intro h hh a c hc hpn
  rcases SepProp.holds_sepConj_iff.mp hh with ⟨hp, hq, _, rfl, hhp, hhq⟩
  simp only [Heap.union] at hc
  cases he : hp.phys a with
  | none => exact hQ hq hhq a c (by simpa [he] using hc) hpn
  | some b =>
    have hb : b = c := by simpa [he] using hc
    subst b
    exact hP hp hhp a c he hpn

theorem sepExists {α : Sort _} {F : α → SepProp} (hF : ∀ x, HeapPnIn (F x) S) :
    HeapPnIn (sepExists F) S := by
  intro h hh
  rcases SepProp.holds_sepExists_iff.mp hh with ⟨x, hx⟩
  exact hF x h hx

theorem pure_left {φ : Prop} (hP : φ → HeapPnIn P S) : HeapPnIn (⌜φ⌝ ∗ P) S := by
  intro h hh
  rcases SepProp.holds_sepConj_iff.mp hh with ⟨hp, hq, _, rfl, hhp, hhq⟩
  rcases SepProp.holds_pure_iff.mp hhp with ⟨rfl, hφ⟩
  simpa [Heap.union, Heap.empty] using hP hφ hq hhq

theorem pointsTo8 (a : BitVec 64) (b : BitVec 8) : HeapPnIn (a ↦₈ b) S := by
  intro h hh x c hc hpn
  rw [holds_pointsTo8_iff] at hh
  subst h
  simp only [Heap.singleton] at hc
  split at hc
  · cases hc
    rcases hpn with ⟨_, h⟩ | h <;> cases h
  · cases hc

theorem pointsTo8RO (a : BitVec 64) (b : BitVec 8) : HeapPnIn (a ↦₈ᵣ b) S := by
  intro h hh x c hc hpn
  rw [holds_pointsTo8RO_iff] at hh
  subst h
  simp only [Heap.singletonRO] at hc
  split at hc
  · cases hc
    rcases hpn with ⟨_, h⟩ | h <;> cases h
  · cases hc

theorem pointsTo8ProtNone {a : BitVec 64} (b : BitVec 8) (ha : S a) :
    HeapPnIn (a ↦₈ₙ b) S := by
  intro h hh x c hc _
  rw [holds_pointsTo8ProtNone_iff] at hh
  subst h
  simp only [Heap.singletonProtNone] at hc
  split at hc
  · rename_i hx
    exact hx ▸ ha
  · cases hc

theorem pointsToBytes (a : BitVec 64) (bs : List (BitVec 8)) : HeapPnIn (a ↦ₛ bs) S := by
  induction bs generalizing a with
  | nil => simpa only [pointsToBytes_nil] using (emp (S := S))
  | cons b bs ih => simpa only [pointsToBytes_cons_def] using sepConj (pointsTo8 a b) (ih (a + 1#64))

theorem pointsToBytesRO (a : BitVec 64) (bs : List (BitVec 8)) : HeapPnIn (a ↦ᵣ bs) S := by
  induction bs generalizing a with
  | nil => simpa only [pointsToBytesRO_nil] using (emp (S := S))
  | cons b bs ih => simpa only [pointsToBytesRO_cons_def] using sepConj (pointsTo8RO a b) (ih (a + 1#64))

theorem pointsTo32 (a : BitVec 64) (b : BitVec 32) : HeapPnIn (a ↦₃₂ b) S :=
  by rw [pointsTo32_eq_pointsToBytes]; exact pointsToBytes a _
theorem pointsTo64 (a : BitVec 64) (b : BitVec 64) : HeapPnIn (a ↦₆₄ b) S :=
  by rw [pointsTo64_eq_pointsToBytes]; exact pointsToBytes a _
theorem pointsToWords64 (a : BitVec 64) (bs : List (BitVec 64)) : HeapPnIn (a ↦₆₄* bs) S := by
  induction bs generalizing a with
  | nil => simpa only [pointsToWords64_nil] using (emp (S := S))
  | cons b bs ih => simpa only [pointsToWords64_cons] using sepConj (pointsTo64 a b) (ih (a + 8#64))

theorem memMapped (a : BitVec 64) (n : Nat) : HeapPnIn (memMapped a n) S := by
  intro h hh x c hc _
  rw [holds_memMapped_iff] at hh
  subst h
  simp [mappedHeap] at hc

theorem memRegion (a : BitVec 64) (n : Nat) : HeapPnIn (memRegion a n) S := by
  intro h hh x c hc hpn
  rcases holds_memRegion_iff.mp hh with ⟨m, rfl⟩
  simp only [regionHeap] at hc
  split at hc
  · cases hc
    rcases hpn with ⟨_, h⟩ | h <;> cases h
  · cases hc

theorem of_empty_footprint (hP : SepProp.FootprintIn P (fun _ => False)) : HeapPnIn P S := by
  intro h hh a c hc _
  exact False.elim (hP h hh a (Or.inl (by rw [hc]; simp)))

theorem bigSep {α : Type} {f : α → SepProp} {xs : List α}
    (h : ∀ x ∈ xs, HeapPnIn (f x) S) : HeapPnIn (BigSep f xs) S := by
  induction xs with
  | nil => exact emp
  | cons x xs ih => exact sepConj (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem setSep {α : Type} {dom : List α} {keep : α → Prop} [DecidablePred keep]
    {f : α → SepProp} (h : ∀ x ∈ dom, keep x → HeapPnIn (f x) S) :
    HeapPnIn (SetSep dom keep f) S := by
  apply bigSep
  intro x hx
  by_cases hk : keep x
  · simpa [hk] using h x hx hk
  · simpa [hk] using (emp (S := S))

theorem ghostMapAuth (γ : GhostName) (m : BitVec 64 → Option Nat) :
    HeapPnIn (ghostMapAuth γ m) S :=
  of_empty_footprint (SepProp.FootprintIn.ghostMapAuth γ m)

theorem byteMap (dom : List (BitVec 64)) (keep : BitVec 64 → Prop) [DecidablePred keep]
    (v : BitVec 64 → BitVec 8) : HeapPnIn (ByteMap dom keep v) S :=
  setSep (fun a _ _ => pointsTo8 a (v a))

theorem protNoneByteMap (dom : List (BitVec 64)) (keep : BitVec 64 → Prop) [DecidablePred keep]
    (v : BitVec 64 → BitVec 8) (hs : ∀ a, keep a → S a) :
    HeapPnIn (ProtNoneByteMap dom keep v) S :=
  setSep (fun a _ hk => pointsTo8ProtNone (v a) (hs a hk))

theorem mappedSet (dom : List (BitVec 64)) (keep : BitVec 64 → Prop) [DecidablePred keep] :
    HeapPnIn (MappedSet dom keep) S :=
  setSep (fun a _ _ => memMapped a 1)

end HeapPnIn

/-- Every inaccessible allocator-owned byte is in the reviewed dynamic cover.
No static interval or virtual-mapping count is used as a physical charge. -/
theorem append_ownedProtNone_in_dynamic {st : MallocngSt} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} (hw : MallocngCountIvsWF b ivs st)
    {a : BitVec 64} (ha : OwnedProtNoneByte st a) : MallocngInIntervals ivs a := by
  rw [hw.2.2.1]
  rcases ha with ⟨p, hp, hin⟩ | ⟨p, hp, hin⟩
  · exact ⟨(p, 4096), by simp [dynamicRootRegions, hp], hin⟩
  · exact ⟨(p, 4096), by simp [dynamicRootRegions, hp], hin⟩

private theorem append_pn_auxvAt {S : BitVec 64 → Prop} (auxvPtr : BitVec 64) :
    HeapPnIn (MallocngAuxvAt auxvPtr) S := by
  unfold MallocngAuxvAt
  exact HeapPnIn.sepExists fun _ =>
    HeapPnIn.sepExists fun _ =>
      HeapPnIn.sepExists fun _ =>
        HeapPnIn.sepExists fun _ =>
          HeapPnIn.sepExists fun _ =>
            HeapPnIn.sepConj (HeapPnIn.pure _)
              (HeapPnIn.sepConj (HeapPnIn.pointsToWords64 _ _)
                (HeapPnIn.pointsToBytes _ _))

private theorem append_pn_auxvState {S : BitVec 64 → Prop}
    (γ : GhostName) (auxvPtr : BitVec 64) (snap : Option MallocngAuxvSnap) :
    HeapPnIn (MallocngAuxvState γ auxvPtr snap) S := by
  unfold MallocngAuxvState
  refine HeapPnIn.sepConj (HeapPnIn.ghostMapAuth _ _) ?_
  rcases snap with _ | ⟨preEntries, randPtr, sufEntries, nullVal, sec⟩
  · exact append_pn_auxvAt auxvPtr
  · exact HeapPnIn.sepConj (HeapPnIn.pure _)
      (HeapPnIn.sepConj (HeapPnIn.pointsToWords64 _ _) (HeapPnIn.pointsTo64 _ _))

private theorem append_pn_runtime {S : BitVec 64 → Prop} (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp : BitVec 64) :
    HeapPnIn (MallocngRuntime A tp) S := by
  unfold MallocngRuntime
  exact HeapPnIn.sepConj
    (HeapPnIn.sepExists fun _ => HeapPnIn.pointsTo32 _ _)
    (HeapPnIn.sepConj (HeapPnIn.pointsTo8 _ _) (HeapPnIn.pointsTo64 _ _))

private theorem append_pn_coreSt (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (brkStart brk : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (st : MallocngSt) (hw : MallocngCountIvsWF b ivs st) :
    HeapPnIn (MallocngCoreStA γ A brkStart brk b.liveCost b.peakCost st)
      (MallocngInIntervals ivs) := by
  unfold MallocngCoreStA MallocngCoreStInflightA MallocngLiveAuth
  exact HeapPnIn.sepConj (HeapPnIn.pure _)
    (HeapPnIn.sepConj (HeapPnIn.ghostMapAuth _ _)
      (HeapPnIn.sepConj (HeapPnIn.pointsToBytes _ _)
        (HeapPnIn.sepConj (HeapPnIn.pointsTo32 _ _)
          (HeapPnIn.sepConj (HeapPnIn.pointsTo32 _ _)
            (HeapPnIn.sepConj (HeapPnIn.pointsTo32 _ _)
              (HeapPnIn.sepConj (HeapPnIn.pointsTo64 _ _)
                (HeapPnIn.sepConj (append_pn_auxvState _ _ _)
                  (HeapPnIn.sepConj (HeapPnIn.byteMap _ _ _)
                    (HeapPnIn.sepConj
                      (HeapPnIn.protNoneByteMap _ _ _ (fun _ h => append_ownedProtNone_in_dynamic hw h))
                      (HeapPnIn.mappedSet _ _))))))))))

/-- A permission-specific footprint for the actual concrete allocator heap:
all its PROT_NONE cells belong to its current dynamic intervals. -/
theorem append_mallocngHeap_protNone (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart brk : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :
    HeapPnIn (mallocngIface.MallocngHeap γ A tp brkStart brk b ivs)
      (MallocngInIntervals ivs) := by
  change HeapPnIn (MallocngHeapImpl γ A tp brkStart brk b ivs) _
  rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
  refine HeapPnIn.sepConj (HeapPnIn.sepConj ?_ ?_) (append_pn_runtime A tp)
  · unfold MallocngRoTablesA MallocngRoTablesAt
    exact HeapPnIn.sepConj (HeapPnIn.pointsToBytesRO _ _)
      (HeapPnIn.sepConj (HeapPnIn.pointsToBytesRO _ _)
        (HeapPnIn.sepConj (HeapPnIn.pointsToBytesRO _ _)
          (HeapPnIn.sepConj (HeapPnIn.pointsToBytesRO _ _) (HeapPnIn.pointsToBytesRO _ _))))
  · apply HeapPnIn.sepExists
    intro st
    exact HeapPnIn.pure_left (append_pn_coreSt γ A brkStart brk b ivs st)


/-- Full environment support, including process metadata, is exactly the
current concrete dynamic interval list. -/
theorem append_mallocngEnv_protNone (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    HeapPnIn (MallocngEnv mallocngIface γ A tp brkStart b ivs s) (MallocngInIntervals ivs) := by
  unfold MallocngEnv
  exact HeapPnIn.sepConj (HeapPnIn.pure _) (append_mallocngHeap_protNone γ A tp brkStart s.brk b ivs)

/-- Allocation tokens contain ghost ownership only, including arbitrary
alignment overhead on a caller's pre-existing block. -/
theorem append_mallocngBlock_protNone {S : BitVec 64 → Prop} (γ : GhostName)
    (p : BitVec 64) (n : Nat) : HeapPnIn (mallocngIface.Block γ p n) S := by
  change HeapPnIn (MallocngBlockToken γ p n) S
  unfold MallocngBlockToken MallocngBlockTokenK
  refine HeapPnIn.sepExists fun k => HeapPnIn.sepConj (HeapPnIn.pure _) ?_
  exact HeapPnIn.of_empty_footprint (SepProp.FootprintIn.ghostMapElem _ _ _)

/-- A matching physical cell at an inaccessible byte must itself be one of
its two inaccessible ownership forms. Lazy-free state is not discarded. -/
theorem append_match_protNone {h : Heap} {m : Memory} {a : BitVec 64} {c : HeapCell}
    (hm : h.Matches m) (hp : m.perm a = some Perm.protNone) (hc : h.phys a = some c) :
    (∃ b, c = .protNone b) ∨ c = .protNoneLazy := by
  simp only [Heap.Matches] at hm
  have hh := hm.1 a c hc
  cases c with
  | protNone b => exact Or.inl ⟨b, rfl⟩
  | protNoneLazy => exact Or.inr rfl
  | rw b => simp [hp, Perm.protNone, Perm.rw] at hh
  | ro b => simp [hp, Perm.protNone] at hh
  | lazy => simp [hp, Perm.protNone, Perm.rw] at hh

/-- The canonical complement preserves every unowned inaccessible byte,
including lazy-free PROT_NONE bytes. This is pointwise physical ownership,
not an inference from mapped-byte bounds. -/
theorem append_complement_protNone {h : Heap} {initial after : Memory} {a : BitVec 64}
    (hm : (h.complement initial).Matches after)
    (hp : initial.perm a = some Perm.protNone) (hn : h.phys a = none) :
    after.perm a = some Perm.protNone := by
  simp only [Heap.Matches] at hm
  by_cases hl : initial.isLazyFree a = true
  · have hc : (h.complement initial).phys a = some .protNoneLazy := by
      simp [Heap.complement, hn, hp, hl, Perm.protNone, Perm.rw]
    exact hm.1 a .protNoneLazy hc
  · have hc : (h.complement initial).phys a = some (.protNone (initial.read8 a)) := by
      simp [Heap.complement, hn, hp, hl, Perm.protNone, Perm.rw]
    exact (hm.1 a (.protNone (initial.read8 a)) hc).2.1

/-- Preserving the allocator call's complement restricts every promotion of
an initially inaccessible byte to the allocator's actual dynamic intervals.
The source-heap witness and complement preservation must come from the real
framed execution; neither is an extra assumption of the intended export. -/
theorem append_protNone_upgrade_of_complement {P : SepProp} {h : Heap}
    {initial after : Memory} {ivs : List (BitVec 64 × Nat)}
    (hP : HeapPnIn P (MallocngInIntervals ivs)) (hh : P.holds h)
    (hinit : h.Matches initial) (hafter : (h.complement initial).Matches after)
    {a : BitVec 64} (hp : initial.perm a = some Perm.protNone)
    (hr : after.perm a = some Perm.rw) : MallocngInIntervals ivs a := by
  cases hc : h.phys a with
  | none =>
    have hp' := append_complement_protNone hafter hp hc
    simp [hr, Perm.rw, Perm.protNone] at hp'
  | some c => exact hP h hh a c hc (append_match_protNone hinit hp hc)


end CaseStudies.AlloyRlp.Proofs
