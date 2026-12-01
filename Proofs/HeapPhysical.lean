module

public import CaseStudies.AlloyRlp.Proofs.HeapResources
public import VerifiedLibraries.Mallocng.Proofs.Internal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- A counting device, not an execution memory: exactly the bytes which are
RW now but were not RW at export entry. Initial RW bytes are never charged
again, even if freed and subsequently reused. -/
def heapRwDelta (initial current : Memory) : Memory :=
  ⟨fun a => if current.perm a = some Perm.rw ∧ initial.perm a ≠ some Perm.rw
    then some (some Perm.rw, 0#8) else none⟩

theorem heapRwDelta_perm (initial current : Memory) (a : BitVec 64) :
    (heapRwDelta initial current).perm a =
      if current.perm a = some Perm.rw ∧ initial.perm a ≠ some Perm.rw
      then some Perm.rw else none := by
  change (match (if current.perm a = some Perm.rw ∧ initial.perm a ≠ some Perm.rw
      then some (some Perm.rw, 0#8) else none) with
    | some (some p, _) => some p.rwx
    | _ => none) = _
  by_cases h : current.perm a = some Perm.rw ∧ initial.perm a ≠ some Perm.rw
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem heap_countRw_balance (initial current : Memory) (a : BitVec 64) (n : Nat) :
    current.countRw a n + (heapRwDelta current initial).countRw a n =
      initial.countRw a n + (heapRwDelta initial current).countRw a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have ht := ih (a + 1#64)
    simp only [Memory.countRw, Memory.countPerm] at ht ⊢
    rw [heapRwDelta_perm, heapRwDelta_perm]
    by_cases hc : current.perm a = some Perm.rw <;>
      by_cases hi : initial.perm a = some Perm.rw <;>
      simp [hc, hi] <;> omega

theorem heap_countRw_le_add_delta (initial current : Memory) (a : BitVec 64) (n : Nat) :
    current.countRw a n ≤ initial.countRw a n + (heapRwDelta initial current).countRw a n := by
  have hb := heap_countRw_balance initial current a n
  omega

theorem heap_rwBytes_balance (initial current : Memory) :
    rwBytes current + rwBytes (heapRwDelta current initial) =
      rwBytes initial + rwBytes (heapRwDelta initial current) := by
  unfold rwBytes
  exact heap_countRw_balance initial current 0#64 (2^64)

/-- The initial RW set plus the current dynamic cover bounds current RW
bytes. Unlike an absolute static-interval bound, this also works for loose,
overlapping static covers and arbitrary caller-owned initial RW mappings. -/
def HeapRwCover (initial current : Memory) (ivs : List (BitVec 64 × Nat)) : Prop :=
  ∀ a, current.perm a = some Perm.rw →
    initial.perm a = some Perm.rw ∨ MallocngInIntervals ivs a

theorem heapRwCover_refl (m : Memory) (ivs : List (BitVec 64 × Nat)) :
    HeapRwCover m m ivs := fun _ hr => Or.inl hr

theorem heap_rwBytes_le_of_cover (initial current : Memory)
    (ivs : List (BitVec 64 × Nat)) (hc : HeapRwCover initial current ivs) :
    rwBytes current ≤ rwBytes initial + (ivs.map Prod.snd).sum := by
  have hd : rwBytes (heapRwDelta initial current) ≤ (ivs.map Prod.snd).sum := by
    apply rwBytes_le_intervals_sum
    intro a ha
    rw [heapRwDelta_perm] at ha
    split at ha
    · rename_i h
      exact (hc a h.1).resolve_left h.2
    · contradiction
  have hb : rwBytes current ≤ rwBytes initial + rwBytes (heapRwDelta initial current) := by
    unfold rwBytes
    exact heap_countRw_le_add_delta initial current 0#64 (2^64)
  omega

/-- An explicit pointwise execution obligation: upgrades of already mapped
non-RW memory must belong to the allocator's current dynamic intervals.
A mapped-delta bound alone does not constrain PROT_NONE-to-RW upgrades. -/
def HeapRwUpgrade (before after : Memory) (ivs : List (BitVec 64 × Nat)) : Prop :=
  ∀ a, (before.perm a).mapped = true → after.perm a = some Perm.rw →
    before.perm a = some Perm.rw ∨ MallocngInIntervals ivs a

theorem heapRwUpgrade_of_perm (before after : Memory)
    (ivs : List (BitVec 64 × Nat)) (hp : ∀ a, after.perm a = before.perm a) :
    HeapRwUpgrade before after ivs := by
  intro a _ hr
  exact Or.inl ((hp a).symm.trans hr)

theorem heapRwUpgrade_mapZero (m : Memory) (base : BitVec 64) (len : Nat)
    (ivs : List (BitVec 64 × Nat)) :
    HeapRwUpgrade m (m.mapZero base len) ivs := by
  intro a hm hr
  apply Or.inl
  rw [Memory.perm_mapZero] at hr
  simpa only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hr

theorem heapRwUpgrade_unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat)
    (ivs : List (BitVec 64 × Nat)) :
    HeapRwUpgrade m (m.unmapNonFrozen base len) ivs := by
  intro a _ hr
  apply Or.inl
  rw [Memory.perm_unmapNonFrozen] at hr
  split at hr
  · contradiction
  · exact hr

/-- For mprotect, ownership of the promoted range is the fact needed to
discharge the pointwise obligation. Frozen-byte handling is retained. -/
theorem heapRwUpgrade_setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat)
    (p : Perm) (ivs : List (BitVec 64 × Nat))
    (hc : ∀ a, (a - base).toNat < len → MallocngInIntervals ivs a) :
    HeapRwUpgrade m (m.setPermNonFrozen base len p) ivs := by
  intro a _ hr
  rw [Memory.perm_setPermNonFrozen] at hr
  split at hr
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr (hc a h.1.1)
  · exact Or.inl hr

/-- All success, rejection and OOM branches of the actual mprotect handler.
The syscall may fail; no successful-allocation premise is used. -/
theorem heapRwUpgrade_execMprotect (s : State) (ivs : List (BitVec 64 × Nat))
    (hc : ∀ a, (a - s.readReg64 .x0).toNat < pageAlignUp (s.readReg64 .x1).toNat →
      MallocngInIntervals ivs a) :
    HeapRwUpgrade s.mem (execMprotect s).mem ivs := by
  unfold execMprotect
  dsimp only
  repeat' split
  all_goals first
    | exact heapRwUpgrade_of_perm _ _ ivs (fun _ => rfl)
    | exact heapRwUpgrade_setPermNonFrozen _ _ _ _ ivs hc

theorem heapRwCover_of_perm (initial before after : Memory)
    (ivs : List (BitVec 64 × Nat)) (hc : HeapRwCover initial before ivs)
    (hp : ∀ a, after.perm a = before.perm a) :
    HeapRwCover initial after ivs := by
  intro a hr
  exact hc a ((hp a).symm.trans hr)

/-- No-orphan transitions forget retired intervals instead of accumulating
all historic mappings. The separate upgrade obligation is not inferred from
that contract. -/
theorem heapRwCover_post (initial before after : Memory)
    (ivs ivsf : List (BitVec 64 × Nat))
    (hc : HeapRwCover initial before ivs)
    (hu : HeapRwUpgrade before after ivs)
    (hn : MallocngNoOrphanMappings ivs ivsf before after) :
    HeapRwCover initial after ivsf := by
  intro a hr
  have hm : (after.perm a).mapped = true := by rw [hr]; rfl
  cases hb : (before.perm a).mapped with
  | false => exact Or.inr (hn a hm (Or.inl hb))
  | true =>
    rcases hu a hb hr with hold | hin
    · rcases hc a hold with hi | hin
      · exact Or.inl hi
      · exact Or.inr (hn a hm (Or.inr hin))
    · exact Or.inr (hn a hm (Or.inr hin))

/-- Transient execution may add the current call's delta intervals. This
also covers OOM states, where no post-call heap is returned. -/
theorem heap_rwBytes_le_of_delta (initial before after : Memory)
    (ivs : List (BitVec 64 × Nat)) (k bound : Nat)
    (hc : HeapRwCover initial before ivs)
    (hu : HeapRwUpgrade before after ivs)
    (hd : MallocngMappedDelta k bound before after) :
    rwBytes after ≤ rwBytes initial + (ivs.map Prod.snd).sum + bound := by
  obtain ⟨delta, _, hds, hdc⟩ := hd
  have hcover : HeapRwCover initial after (ivs ++ delta) := by
    intro a hr
    have hm : (after.perm a).mapped = true := by rw [hr]; rfl
    rcases hdc a hm with hold | ⟨iv, hiv, hin⟩
    · rcases hu a hold hr with holdrw | hin
      · rcases hc a holdrw with hi | ⟨iv, hiv, hin⟩
        · exact Or.inl hi
        · exact Or.inr ⟨iv, List.mem_append_left _ hiv, hin⟩
      · obtain ⟨iv, hiv, hin⟩ := hin
        exact Or.inr ⟨iv, List.mem_append_left _ hiv, hin⟩
    · exact Or.inr ⟨iv, List.mem_append_right _ hiv, hin⟩
  have hb := heap_rwBytes_le_of_cover initial after (ivs ++ delta) hcover
  simp only [List.map_append, List.sum_append] at hb
  omega

theorem heap_rwBytes_reserve (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request peak : Nat)
    (hpc : budget.peakCost ≤ heapPeakCost h n)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
    (hc : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem) :
    rwBytes sf.mem ≤ rwBytes sInit.mem + heapMappedReserve h n := by
  have hb := heap_rwBytes_le_of_delta sInit.mem s0.mem sf.mem ivs
    16 (MallocngStepBound request peak) hc hu hd
  have hs := heap_stepBound_le h n request peak hr hp
  have hcost := Nat.mul_le_mul_left MallocngLinearFactor hpc
  unfold heapMappedReserve
  omega

/-- OOM discharge now requires pointwise ownership/permission and execution
conservation facts, rather than an assumed numeric physical bound. These
remain proof obligations for the actual allocator calls, not new public
export preconditions. -/
theorem heap_oom_false_of_rwCover (h : HeapContext) (n : Nat) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hf : HeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ heapPeakCost h n)
    (hpn : budget.peakCount ≤ heapPeakCount h)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
    (hsan : MallocngSanitizedSvc svc)
    (hconserve : physPlusRw sf = physPlusRw sInit)
    (hrw : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs)
    (ho : MallocngOomCond svc request peak s0 sf) : False :=
  heap_oom_false_of_rw_bound h n sInit s0 sf budget ivs svc request peak hf
    hpc hpn hil his hc hr hp hsan hconserve
    (heap_rwBytes_reserve h n sInit s0 sf budget ivs request peak hpc his hr hp
      hrw hu ho.2.2.2.1) ho

end CaseStudies.AlloyRlp.Proofs
