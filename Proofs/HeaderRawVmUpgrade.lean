module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawVmPhysical
public import CaseStudies.AlloyRlp.Proofs.HeapPhysical
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Reserving a PROT_NONE range cannot introduce RW permissions, even
when the original memory has arbitrary protection-bit combinations. -/
theorem raw_rw_subset_reserve (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, ((m.mapZero base len).setPermNonFrozen base len Perm.protNone).perm a =
      some Perm.rw → m.perm a = some Perm.rw := by
  intro a hr
  rw [Memory.perm_setPermNonFrozen] at hr
  split at hr
  · cases hr
  · rename_i hn
    by_cases hin : (a - base).toNat < len
    · apply False.elim
      apply hn
      rw [hr]
      simp only [hin, decide_true]
      rfl
    · simpa only [Memory.perm_mapZero, hin, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] using hr

/-- Fixed decommit can only remove RW permissions. The argument retains
all frozen-byte cases and does not classify the caller's initial mappings. -/
theorem raw_rw_subset_decommit (m : Memory) (base : BitVec 64) (len : Nat) :
    ∀ a, (((m.unmapNonFrozen base len).mapZero base len).setPermNonFrozen
      base len Perm.protNone).perm a = some Perm.rw → m.perm a = some Perm.rw := by
  intro a hr
  have hu := raw_rw_subset_reserve (m.unmapNonFrozen base len) base len a hr
  rw [Memory.perm_unmapNonFrozen] at hu
  split at hu
  · contradiction
  · exact hu

theorem raw_rw_upgrade_of_subset (before after : Memory)
    (ivs : List (BitVec 64 × Nat))
    (h : ∀ a, after.perm a = some Perm.rw → before.perm a = some Perm.rw) :
    HeapRwUpgrade before after ivs := fun a _ hr => Or.inl (h a hr)

/-- Internal refinement retaining the original wrapper contract and adding
its actual permission-upgrade law on normal and terminal OOM outcomes. -/
def rawVmUpgradeSpec {α : Type} (ivs : List (BitVec 64 × Nat)) (spec : Spec α) : Spec α :=
  { spec with
    post := fun x s0 sf => ⌜HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗ spec.post x s0 sf
    onOom := fun x s0 sf => ⌜HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗ spec.onOom x s0 sf }

theorem raw_vm_upgrade_ok {α : Type} {P : Program} {entry : BitVec 64}
    {spec : Spec α} (ivs : List (BitVec 64 × Nat)) (h : subroutine_ok P entry spec)
    (hnormal : ∀ x R s0 sf, (s0.mem ⊨ spec.pre x s0 ∗ R) →
      (sf.mem ⊨ spec.post x s0 sf ∗ R) → HeapRwUpgrade s0.mem sf.mem ivs)
    (hoom : ∀ x R s0 sf, (s0.mem ⊨ spec.pre x s0 ∗ R) →
      (sf.mem ⊨ spec.onOom x s0 sf ∗ R) → HeapRwUpgrade s0.mem sf.mem ivs) :
    subroutine_ok P entry (rawVmUpgradeSpec ivs spec) := by
  refine subroutine_ok_iff.mpr fun x R s0 hpc hrun hpre hsp => ?_
  have hex := subroutine_ok_iff.mp h x R s0 hpc hrun hpre hsp
  refine hex.mono_outcome fun sf hout => ?_
  dsimp only [SubroutineOutcome] at hout ⊢
  rcases hout with ⟨hret, habi, hp⟩ | hpanic | hexit | ⟨hstatus, hp⟩
  · left
    refine ⟨hret, habi, ?_⟩
    change sf.mem ⊨ (⌜HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗ spec.post x s0 sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨hnormal x R s0 sf hpre hp, hp⟩
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr (Or.inl hexit))
  · right; right; right
    refine ⟨hstatus, ?_⟩
    change sf.mem ⊨ (⌜HeapRwUpgrade s0.mem sf.mem ivs⌝ ∗ spec.onOom x s0 sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨hoom x R s0 sf hpre hp, hp⟩

/-- Actual anonymous RW mmap only maps fresh bytes; it cannot promote
previously mapped non-RW bytes on either real outcome. -/
theorem rawAllocator_mmapRw_upgrade_ok [RlpRawPlaced] (tp : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2) :
    subroutine_ok (rawPC33.rebase rawPl33.base (fun _ => none)) rawPl33.base
      (rawVmUpgradeSpec [] (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMmapRwSpec tp errnoVal rawLen))) := by
  apply raw_vm_upgrade_ok [] (rawAllocator_mmapRw_ok tp errnoVal rawLen hpos hmax)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapRwSpec,
      sepExists_sepConj_left] at hp
    rw [satisfies_sepExists] at hp
    obtain ⟨base, hp⟩ := hp
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, _, _, _, _, hperm, _⟩
    simpa only [HeapRwUpgrade, hperm] using heapRwUpgrade_mapZero s0.mem base (pageAlignUp rawLen) []
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapRwSpec,
      satisfies_pure_sepConj] at hp
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hp.1.2.2.2.1 a)

/-- Actual reservation cannot promote any original mapped byte to RW. -/
theorem rawAllocator_mmapReserve_upgrade_ok [RlpRawPlaced] (tp : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2) :
    subroutine_ok (rawPC33.rebase rawPl33.base (fun _ => none)) rawPl33.base
      (rawVmUpgradeSpec [] (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMmapReserveSpec tp errnoVal rawLen))) := by
  apply raw_vm_upgrade_ok [] (rawAllocator_mmapReserve_ok tp errnoVal rawLen hpos hmax)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapReserveSpec,
      sepExists_sepConj_left] at hp
    rw [satisfies_sepExists] at hp
    obtain ⟨base, hp⟩ := hp
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, _, _, _, _, hperm, _⟩
    apply raw_rw_upgrade_of_subset
    intro a hr
    exact raw_rw_subset_reserve s0.mem base (pageAlignUp rawLen) a (by rwa [← hperm])
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapReserveSpec,
      satisfies_pure_sepConj] at hp
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hp.1.2.2.2.1 a)

/-- Real fixed decommit removes RW backing and keeps its reservation;
no original non-RW permission can be promoted to RW. -/
theorem rawAllocator_mmapDecommit_upgrade_ok [RlpRawPlaced] (tp addr : BitVec 64)
    (errnoVal : BitVec 32) (bs : List (BitVec 8)) (len : Nat)
    (hbs : bs.length = len) (hpos : 0 < len) (hl : 4096 ∣ len)
    (hmin : 65536 ≤ addr.toNat) (ha : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48) :
    subroutine_ok (rawPC33.rebase rawPl33.base (fun _ => none)) rawPl33.base
      (rawVmUpgradeSpec [] (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMmapDecommitSpec tp addr errnoVal bs len))) := by
  apply raw_vm_upgrade_ok []
    (rawAllocator_mmapDecommit_ok tp addr errnoVal bs len hbs hpos hl hmin ha hfit)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapDecommitSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hp
    apply raw_rw_upgrade_of_subset
    intro a hr
    exact raw_rw_subset_decommit s0.mem addr len a (by rwa [← hp.1.2.2.2.2.1])
  · intro x R s0 sf _ hp
    exact (not_satisfies_false_sepConj hp).elim

/-- The real munmap wrapper cannot promote old mapped bytes. -/
theorem rawAllocator_munmap_upgrade_ok [RlpRawPlaced] (addr : BitVec 64) (rawLen : Nat)
    (hpos : 0 < rawLen) (ha : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + pageAlignUp rawLen ≤ 2^48) :
    subroutine_ok (rawPC37.rebase rawPl37.base (fun _ => none)) rawPl37.base
      (rawVmUpgradeSpec [] (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMunmapSpec addr rawLen))) := by
  apply raw_vm_upgrade_ok []
    (rawAllocator_munmap_ok addr rawLen hpos ha hfit)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMunmapSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hp
    simpa only [HeapRwUpgrade, hp.1.2.2.2.2.1] using
      heapRwUpgrade_unmapNonFrozen s0.mem addr (pageAlignUp rawLen) []
  · intro x R s0 sf _ hp
    exact (not_satisfies_false_sepConj hp).elim

end CaseStudies.AlloyRlp.Proofs.Raw
