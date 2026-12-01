module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMprotect

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- A hook-free standard-handler caller may enter the actual Tier C
RW-mprotect wrapper. Its stronger physical post survives cross-block transport.
No whole-stock loading or allocator-success premise is used. -/
theorem tierCAllocatorVm_mprotectRw_cross [RlpTierCHeapPlaced]
    (P : Program) (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat) (hbs : bs.length = len)
    (hpos : 0 < len) (hl : 4096 ∣ len) (ha : 4096 ∣ addr.toNat)
    (hf : addr.toNat + len ≤ 2^48) :
    subroutine_ok P tierCVmPl35.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMprotectSpec nestedMpl addr bs len)) := by
  exact MultiPlacedLib.subroutine_ok_of_block (P := P) (j := 35) (by decide)
    (tierCAllocatorVm_mprotectRw_ok addr bs len hbs hpos hl ha hf) hn hs

/-- The physical clause of both wrapper outcomes is exactly the existing
conservation invariant, even when a frame owns other writable mappings. -/
theorem tierCAllocatorVm_mprotect_post_physical (mpl : MultiPlacement)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (s0 sf : State) (R : SepProp)
    (hm : sf.mem ⊨ (tierCAllocatorVmMprotectSpec mpl addr bs len).post () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 := by
  simp only [tierCAllocatorVmMprotectSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
  exact hm.1.2.2.2.2.2.2

theorem tierCAllocatorVm_mprotect_oom_physical (mpl : MultiPlacement)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (s0 sf : State) (R : SepProp)
    (hm : sf.mem ⊨ (tierCAllocatorVmMprotectSpec mpl addr bs len).onOom () s0 sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] := by
  simp only [tierCAllocatorVmMprotectSpec, satisfies_pure_sepConj] at hm
  exact ⟨hm.1.2.2.2.2.2.2,
    heapRwUpgrade_of_perm _ _ [] (congrFun hm.1.2.2.2.1)⟩

/-- Local physical sufficiency rules out the wrapper's actual terminal OOM.
Conservation and unchanged OOM permissions derive the equality of available
physical bytes; it is not assumed in the reviewed allocator contract. -/
theorem tierCAllocatorVm_mprotect_oom_false (mpl : MultiPlacement)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (s0 sf : State) (R : SepProp) (hreserve : len ≤ s0.physMemAvail)
    (hm : sf.mem ⊨ (tierCAllocatorVmMprotectSpec mpl addr bs len).onOom () s0 sf ∗ R) :
    False := by
  have hc := (tierCAllocatorVm_mprotect_oom_physical mpl addr bs len s0 sf R hm).1
  simp only [tierCAllocatorVmMprotectSpec, satisfies_pure_sepConj] at hm
  have hp := rwBytes_congr (congrFun hm.1.2.2.2.1)
  unfold physPlusRw at hc
  omega

/-- Remove only an impossible internal wrapper outcome, preserving the exact
precondition, successful postcondition and arbitrary spatial frame. -/
theorem tierCAllocatorVm_mprotect_total {P : Program} {target : BitVec 64}
    {pre : SepProp} {post : State → SepProp → Prop}
    (mpl : MultiPlacement) (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (s0 : State) (hreserve : len ≤ s0.physMemAvail)
    (h : SepWP P target s0 pre post
      (fun sf => (tierCAllocatorVmMprotectSpec mpl addr bs len).onOom () s0 sf)) :
    SepWP P target s0 pre post := by
  unfold SepWP at h ⊢
  intro R hm hcl
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with hret | ⟨hst, hoom⟩
  · exact Or.inl hret
  · exact False.elim (tierCAllocatorVm_mprotect_oom_false mpl addr bs len s0 sf R hreserve hoom)

end CaseStudies.AlloyRlp.Proofs
