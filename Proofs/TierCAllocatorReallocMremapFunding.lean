module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapSetup
public import VerifiedLibraries.Mallocng.Proofs.PlacedReallocMremapHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Tight16 ownership leaves zero alignment overhead. The real live-slot
invariant therefore bounds the individual-mmap user offset by 255*16. -/
theorem realloc_zero_overhead_offset {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWF base brkStart brk liveCost peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) {idx : Nat} (hi : idx < g.slots.length)
    {p : BitVec 64} {oldSz oldEff : Nat}
    (hs : g.slots[idx]'hi = .liveUser p oldSz oldEff) (hov : st.liveMap.ov p = 0) :
    p.toNat - (g.slotStart idx).toNat ≤ 4080 := by
  have hsw := (hwf.groups_wf g hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hi
  rw [hs] at hsw
  obtain ⟨_, _, _, _, _, _, _, _, ⟨hOff, _, hOver⟩, _⟩ := hsw
  rw [hov] at hOver
  omega

/-- The actual mremap page request fits the unchanged reviewed step reserve
for a zero-overhead vector allocation; the coarse 2^31 alignment allowance
is unnecessary because ownership determines the real offset. -/
theorem realloc_mremap_needed_le_reserve (h : HeapContext) (n : TierCFundingProfile) (request extra : Nat)
    (hreq : request ≤ tierCFundingMaxRequest n) (hoff : extra ≤ 4080) :
    ((request + extra + 4115) / 4096) * 4096 ≤ tierCFundingStepReserve h n := by
  have hBound : MallocngStepBound request 0 ≤ tierCFundingStepReserve h n :=
    tierCFunding_stepBound_le h n request 0 hreq (Nat.zero_le _)
  have hPages : ((request + extra + 4115) / 4096) * 4096 ≤ pageAlignUp (request + 8192) := by
    unfold pageAlignUp PAGE_SIZE
    exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (by omega))
  unfold MallocngStepBound at hBound
  omega

/-- Current reviewed reserve and the actual owned live slot fund the real
MAYMOVE syscall. No allocation-success or arbitrary alignment premise. -/
theorem realloc_mremap_owned_funding (h : HeapContext) (n : TierCFundingProfile) (request oldLen : Nat) (s : State)
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWF base brkStart brk liveCost peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hi : 0 < g.slots.length)
    {p : BitVec 64} {oldSz oldEff : Nat}
    (hs : g.slots[0]'hi = .liveUser p oldSz oldEff) (hov : st.liveMap.ov p = 0)
    (hreq : request ≤ tierCFundingMaxRequest n) (hres : tierCFundingStepReserve h n ≤ s.physMemAvail) :
    pageAlignUp (((request + (p.toNat - (g.slotStart 0).toNat) + 4115) / 4096) * 4096) ≤
      s.physMemAvail + oldLen := by
  have hOff := realloc_zero_overhead_offset hwf hg hi hs hov
  have hBound := realloc_mremap_needed_le_reserve h n request _ hreq hOff
  have hDvd : 4096 ∣ ((request + (p.toNat - (g.slotStart 0).toNat) + 4115) / 4096) * 4096 :=
    Nat.dvd_mul_left 4096 _
  rw [pageAlignUp_of_dvd_4096 hDvd]
  omega

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
