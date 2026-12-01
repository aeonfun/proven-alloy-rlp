module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingBudget
public import VerifiedLibraries.Mallocng.Proofs.PlacedReallocMremapHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000

/-- The live old slot's effective charge, including real alignment overhead,
is already covered by the current allocator budget. -/
theorem append_realloc_old_effective_bound
    {base brkStart brk : BitVec 64} {b : MallocngBudget} {st : MallocngSt}
    (hwf : MallocngWF base brkStart brk b.liveCost b.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hi : idx < g.slots.length)
    {p : BitVec 64} {oldSize oldEffective : Nat}
    (hslot : g.slots[idx]'hi = .liveUser p oldSize oldEffective) : oldEffective ≤ b.liveCost :=
  Nat.le_trans (liveUser_cost_count_le_totals hg hi hslot).1 hwf.effCost_le_live

/-- The actual large-group mremap request is bounded by real old effective
cost and the new request. It does not require the coarse 2 GiB allowance to
be affordable. The bound is a consequence of the existing heap invariant. -/
theorem append_realloc_mremap_budget_bound
    {base brkStart brk : BitVec 64} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hcount : MallocngCountIvsWF b ivs st)
    (hwf : MallocngWF base brkStart brk b.liveCost b.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hi : idx < g.slots.length)
    {p : BitVec 64} {oldSize oldEffective newSize : Nat}
    (hslot : g.slots[idx]'hi = .liveUser p oldSize oldEffective)
    (hclass : g.sc = 63) (hlarge : 131051 < newSize) (hmax : newSize ≤ MallocngMaxAllocSize) :
    pageAlignUp (newSize + (p.toNat - (g.slotStart 0).toNat) + 20) ≤
      b.liveCost + max newSize VerifiedLibraries.Mallocng.MallocngMinBlockCost + 8195 := by
  have hinfo := sc63_liveUser_bounds hcount hwf hg hi hslot hclass hlarge hmax
  dsimp only at hinfo
  rcases hinfo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpage, _, _, _, _, _, heff⟩
  have hold := append_realloc_old_effective_bound hwf hg hi hslot
  rw [← hpage]
  omega

/-- At a reviewed append budget, the actual mremap request is covered by the
reviewed historical peak cost (plus its explicit page/slack constant). -/
theorem append_realloc_mremap_reviewed_bound (h : HeapContext) (n original capacity : Nat)
    {base brkStart brk : BitVec 64} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hbudget : AppendBudgetInvariant h n original capacity b)
    (hcount : MallocngCountIvsWF b ivs st)
    (hwf : MallocngWF base brkStart brk b.liveCost b.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hi : idx < g.slots.length)
    {p : BitVec 64} {oldSize oldEffective newSize : Nat}
    (hslot : g.slots[idx]'hi = .liveUser p oldSize oldEffective)
    (hold : 8 * capacity ≤ tierCMaxRequest n) (hclass : g.sc = 63)
    (hlarge : 131051 < newSize) (hreq : newSize ≤ tierCMaxRequest n)
    (hmax : newSize ≤ MallocngMaxAllocSize) :
    pageAlignUp (newSize + (p.toNat - (g.slotStart 0).toNat) + 20) ≤ tierCPeakCost h n + 8195 := by
  have hreal := append_realloc_mremap_budget_bound hcount hwf hg hi hslot hclass hlarge hmax
  have hcold : tierCBlockCost [8 * capacity] ≤
      max (tierCMaxRequest n) VerifiedLibraries.Mallocng.MallocngMinBlockCost := by
    rw [append_block_cost]
    split
    · exact Nat.zero_le _
    · exact Nat.max_le.mpr ⟨Nat.le_trans hold (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have hcnew : max newSize VerifiedLibraries.Mallocng.MallocngMinBlockCost ≤
      max (tierCMaxRequest n) VerifiedLibraries.Mallocng.MallocngMinBlockCost :=
    Nat.max_le.mpr ⟨Nat.le_trans hreq (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  have hadd := tierCAddedCost_two_blocks n
  unfold AppendBudgetInvariant at hbudget
  unfold tierCPeakCost
  omega

/- These are actual invariant/request bounds, not yet an OOM exclusion proof:
reaching the allocator syscall, permission/physical conservation and its refused
request still have to be connected to the complete append execution. -/

end CaseStudies.AlloyRlp.Proofs
