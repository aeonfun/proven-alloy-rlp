module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMmap
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMremap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Exact unchanged permissions and physical bytes preserve both invariants
needed between allocator calls, with any dynamic interval list. -/
theorem tierCAllocatorVm_unchanged {s0 sf : State}
    (hp : sf.mem.perm = s0.mem.perm) (hf : sf.physMemAvail = s0.physMemAvail)
    (ivs : List (BitVec 64 × Nat)) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  constructor
  · unfold physPlusRw
    rw [hf, rwBytes_congr (congrFun hp)]
  · exact heapRwUpgrade_of_perm _ _ ivs (congrFun hp)

/-- A real remap cannot promote unrelated previously mapped bytes. The
handler's actual destination-gap check is essential: the raw remap memory
operation alone does not imply this fact. Old mapping ownership allows an
in-place move or extension without an extra dynamic-interval premise. -/
theorem tierCAllocatorVm_remap_upgrade (m : Memory) (oldBase newBase : BitVec 64)
    (oldSize newSize : Nat) (ivs : List (BitVec 64 × Nat))
    (hold : ∀ a, (a - oldBase).toNat < oldSize → m.perm a = some Perm.rw)
    (hcan : (m.unmapNonFrozen oldBase oldSize).canMap newBase newSize = true) :
    HeapRwUpgrade m (m.remapRw oldBase oldSize newBase newSize) ivs := by
  intro a hm hr
  apply Or.inl
  rw [Memory.perm_remapRw_raw] at hr
  split at hr
  · exact hr
  · split at hr
    · rename_i hin
      by_cases ho : (a - oldBase).toNat < oldSize
      · exact hold a ho
      · rw [Memory.canMap, Memory.allPerm_iff] at hcan
        have hc := hcan (a - newBase).toNat hin
        have ha : newBase + BitVec.ofNat 64 (a - newBase).toNat = a := by bv_arith
        rw [ha, Memory.perm_unmapNonFrozen] at hc
        simp only [decide_eq_false ho, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hm] at hc
        contradiction
    · split at hr
      · contradiction
      · exact hr

/-- Both exact physical conservation and the no-promotion invariant follow
from the actual anonymous RW wrapper's returned post, under arbitrary frames. -/
theorem tierCAllocatorVm_mmapRw_accounting (tp : BitVec 64) (errno : BitVec 32)
    (rawLen : Nat) (s0 sf : State) (R : SepProp)
    (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapRwSpec tp errno rawLen).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMmapRwSpec, sepExists_sepConj_left, satisfies_sepExists] at hm
  obtain ⟨base, hm⟩ := hm
  simp only [sepConj_assoc, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, _, _, _, _, hp, _, hc⟩
  exact ⟨hc, tierCAllocatorVm_mmapRw_upgrade hp ivs⟩

theorem tierCAllocatorVm_mmapReserve_accounting (tp : BitVec 64) (errno : BitVec 32)
    (rawLen : Nat) (s0 sf : State) (R : SepProp)
    (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapReserveSpec tp errno rawLen).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMmapReserveSpec, sepExists_sepConj_left, satisfies_sepExists] at hm
  obtain ⟨base, hm⟩ := hm
  simp only [sepConj_assoc, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, _, _, _, _, hp, _, hc, _⟩
  exact ⟨hc, tierCAllocatorVm_mmapReserve_upgrade hp ivs⟩

theorem tierCAllocatorVm_mmapDecommit_accounting (tp addr : BitVec 64) (errno : BitVec 32)
    (bs : List (BitVec 8)) (len : Nat) (s0 sf : State) (R : SepProp)
    (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapDecommitSpec tp addr errno bs len).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMmapDecommitSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, hp, _, hc⟩
  exact ⟨hc, tierCAllocatorVm_mmapDecommit_upgrade hp ivs⟩

theorem tierCAllocatorVm_munmap_accounting (addr : BitVec 64) (rawLen : Nat)
    (s0 sf : State) (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMunmapSpec addr rawLen).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMunmapSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, hp, _, _, hc⟩
  exact ⟨hc, tierCAllocatorVm_munmap_upgrade hp ivs⟩

/-- Remap's recoverable failure and successful in-place/moving outcomes all
preserve the invariants. The original old range is fully owned by its caller. -/
theorem tierCAllocatorVm_mremap_accounting (tp oldAddr : BitVec 64) (errno : BitVec 32)
    (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat)
    (s0 sf : State) (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hold : ∀ a, (a - oldAddr).toNat < oldLen → s0.mem.perm a = some Perm.rw)
    (hm : sf.mem ⊨ (tierCAllocatorVmMremapSpec tp oldAddr errno oldBs oldLen newRawLen).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMremapSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
  refine ⟨hm.1.2.2, ?_⟩
  have hr := Satisfies.drop_left hm.2
  by_cases he : sf.readReg64 .x0 = BitVec.allOnes 64
  · rw [ite_eq_left he, sepConj_assoc, satisfies_pure_sepConj] at hr
    exact heapRwUpgrade_of_perm _ _ ivs (congrFun hr.1.2.1)
  · rw [ite_eq_right he] at hr
    simp only [sepExists_sepConj_left, satisfies_sepExists] at hr
    obtain ⟨base, hr⟩ := hr
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hr
    rcases hr.1 with ⟨_, _, _, _, _, _, hp, _, hcan⟩
    intro a hm' hrf
    apply tierCAllocatorVm_remap_upgrade s0.mem oldAddr base oldLen
      (pageAlignUp newRawLen) ivs hold hcan a hm'
    simpa only [← hp] using hrf

/-- Terminal anonymous-mmap OOM leaves permissions and available physical
bytes unchanged. The invariant is checked at the real wrapper entry. -/
theorem tierCAllocatorVm_mmapRw_oom_accounting (tp : BitVec 64) (errno : BitVec 32)
    (rawLen : Nat) (s0 sf : State) (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapRwSpec tp errno rawLen).onOom () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMmapRwSpec, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, hp, hf, _, _⟩
  exact tierCAllocatorVm_unchanged hp hf ivs

theorem tierCAllocatorVm_mmapReserve_oom_accounting (tp : BitVec 64) (errno : BitVec 32)
    (rawLen : Nat) (s0 sf : State) (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapReserveSpec tp errno rawLen).onOom () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMmapReserveSpec, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, hp, hf, _, _⟩
  exact tierCAllocatorVm_unchanged hp hf ivs

theorem tierCAllocatorVm_mremap_oom_accounting (tp oldAddr : BitVec 64) (errno : BitVec 32)
    (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat)
    (s0 sf : State) (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ (tierCAllocatorVmMremapSpec tp oldAddr errno oldBs oldLen newRawLen).onOom () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMremapSpec, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, hp, _, _, hf⟩
  exact tierCAllocatorVm_unchanged hp hf ivs

end CaseStudies.AlloyRlp.Proofs
