module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorEntryModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaPromote

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- A protected allocator byte is covered by the current dynamic intervals,
not merely by a historic or static mapping cover. -/
theorem tierCAllocatorModel_protected_cover {st : MallocngSt}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hi : MallocngCountIvsWF b ivs st) {a : BitVec 64}
    (ha : OwnedProtNoneByte st a) : MallocngInIntervals ivs a := by
  rw [hi.2.2.1]
  rcases ha with ⟨gp, hg, hin⟩ | ⟨ap, hp, hin⟩
  · exact ⟨(gp, 4096), by simp [dynamicRootRegions, hg], hin⟩
  · exact ⟨(ap, 4096), by simp [dynamicRootRegions, hp], hin⟩

/-- The actual first unactivated metadata page follows from the count and
full concrete WF invariant. Alignment, address-space fit and exact zero
contents are proved; none is a new public input restriction. -/
theorem tierCAllocatorModel_available_page {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hn : st.ctx.availMetaAreaCount ≠ 0#64) :
    st.ctx.availMetaAreas ∈ st.availMetaPages ∧
    4096 ≤ st.ctx.availMetaAreas.toNat ∧
    4096 ∣ st.ctx.availMetaAreas.toNat ∧
    st.ctx.availMetaAreas.toNat + 4096 ≤ 2^48 ∧
    readBytesFromMap st.byteVal st.ctx.availMetaAreas 4096 = List.replicate 4096 0#8 := by
  have hn' : 0 < st.ctx.availMetaAreaCount.toNat := by
    have hz := BitVec.eq_of_toNat_eq (x := st.ctx.availMetaAreaCount) (y := 0#64)
    by_cases he : st.ctx.availMetaAreaCount.toNat = 0
    · exact False.elim (hn (hz (by simpa using he)))
    · omega
  have hm : st.ctx.availMetaAreas ∈ st.availMetaPages := by
    rw [hw.guard_avail_wf.2.2.1]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hn', by simp⟩
  obtain ⟨hlo, hal, hfit, hzero⟩ := hw.guard_avail_wf.2.2.2 _ hm
  exact ⟨hm, hlo, Nat.dvd_of_mod_eq_zero hal, hfit, hzero⟩

/-- All concrete core ownership except the one borrowed protected metadata
page. The old model's pure WF is retained as a structural fact; its removed
page is represented separately with its actual new permissions. -/
def tierCAllocatorCoreWithoutPage (inflight : Nat) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (brkStart brk : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (ap : BitVec 64) : SepProp :=
  ⌜MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st⌝ ∗
  MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗
  (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
  ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
  ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
  ProtNoneByteMap st.masterDom
    (fun a => OwnedProtNoneByte st a ∧ ¬ InRegion ap 4096 a) st.byteVal ∗
  MappedSet st.masterDom (OwnedMappedByte st)

/-- Borrow exactly the real first available page from concrete core ownership.
Every context word, ghost authority, other protected page, RW byte, auxv
resource and mapping reservation remains in the explicit separating frame. -/
theorem tierCAllocatorModel_extract_available_page {inflight : Nat} {γ : GhostName}
    {A : VerifiedLibraries.Mallocng.MallocngAddrs} {brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hw : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st)
    (hn : st.ctx.availMetaAreaCount ≠ 0#64) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st =
      (st.ctx.availMetaAreas ↦ₙ List.replicate 4096 0#8) ∗
        tierCAllocatorCoreWithoutPage inflight γ A brkStart brk liveCost peakCost
          st st.ctx.availMetaAreas := by
  have hp := tierCAllocatorModel_available_page hw hn
  have hkeep : ∀ a, InRegion st.ctx.availMetaAreas 4096 a → OwnedProtNoneByte st a :=
    fun a ha => Or.inr ⟨_, hp.1, ha⟩
  have he := ProtNoneByteMap_extract_slice hw.masterDom_wf.1 st.byteVal
    st.ctx.availMetaAreas (n := 4096) (by decide)
    (fun a ha => hw.masterDom_wf.2.1 a (Or.inr (Or.inl (hkeep a ha)))) hkeep
  rw [hp.2.2.2.2] at he
  unfold MallocngCoreStInflightA tierCAllocatorCoreWithoutPage
  rw [he]
  ac_rfl

/-- Borrowing the page is exactly reversible while its protection is
unchanged. This records the full resource equality, including mapping tokens. -/
theorem tierCAllocatorModel_restore_available_page {inflight : Nat} {γ : GhostName}
    {A : VerifiedLibraries.Mallocng.MallocngAddrs} {brkStart brk : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hw : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st)
    (hn : st.ctx.availMetaAreaCount ≠ 0#64) :
    (st.ctx.availMetaAreas ↦ₙ List.replicate 4096 0#8) ∗
        tierCAllocatorCoreWithoutPage inflight γ A brkStart brk liveCost peakCost
          st st.ctx.availMetaAreas =
      MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st :=
  (tierCAllocatorModel_extract_available_page hw hn).symm

/-- The page-promotion upgrade obligation is discharged from the actual
current model, with no independent interval-cover assumption. -/
theorem tierCAllocatorModel_available_upgrade {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {s0 sf : State}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hn : st.ctx.availMetaAreaCount ≠ 0#64)
    (hp : sf.mem.perm = (s0.mem.setPermNonFrozen st.ctx.availMetaAreas 4096 Perm.rw).perm) :
    HeapRwUpgrade s0.mem sf.mem ivs := by
  have hm := (tierCAllocatorModel_available_page hw hn).1
  exact tierCAllocatorVm_mprotect_upgrade hp ivs
    (fun a ha => tierCAllocatorModel_protected_cover hi (Or.inr ⟨_, hm, ha⟩))

end CaseStudies.AlloyRlp.Proofs
