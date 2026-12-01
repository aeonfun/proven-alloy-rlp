module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoOrphanProtected
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every initially mapped non-heap byte remains in the static cover, while
new mappings and tracked dynamic mappings use the current no-orphan cover. -/
theorem append_mappedCover_of_noOrphan {initial current : Memory}
    {static ivs0 ivs : List (BitVec 64 × Nat)}
    (hc : ∀ a, (initial.perm a).mapped = true → MallocngInIntervals (static ++ ivs0) a)
    (hn : MallocngNoOrphanMappings ivs0 ivs initial current) :
    ∀ a, (current.perm a).mapped = true → MallocngInIntervals (static ++ ivs) a := by
  intro a hm
  cases hi : (initial.perm a).mapped with
  | false =>
    obtain ⟨iv, hiv, hin⟩ := hn a hm (Or.inl hi)
    exact ⟨iv, List.mem_append_right _ hiv, hin⟩
  | true =>
    obtain ⟨iv, hiv, hin⟩ := hc a hi
    rcases List.mem_append.mp hiv with hs | hd
    · exact ⟨iv, List.mem_append_left _ hs, hin⟩
    · obtain ⟨iv', hiv', hin'⟩ := hn a hm (Or.inr ⟨iv, hd, hin⟩)
      exact ⟨iv', List.mem_append_right _ hiv', hin'⟩

theorem appendFailureEnvIvsAt_bounds {mpl : MultiPlacement} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {s : State} (h : AppendFailureEnvIvsAt mpl b ivs s) :
    ivs.length ≤ 48 + 2 * b.peakCount ∧
      (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
      (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48) := by
  rcases h with ⟨γ, tp, brkStart, hm⟩
  have hh := Satisfies.of_sep_right hm
  rcases SepProp.satisfies_iff.mp hh with ⟨heap, hheap, _⟩
  exact (mallocngHeap_footprint_bound γ _ tp brkStart s.brk b ivs heap hheap).2.1

/-- With actual budgets, requests, intervals and no-orphan now retained,
the numeric OOM contradiction reduces to the residual noncanonical writable
permission obligation. This is an internal implication: that obligation must
still be proved from execution, never supplied as an export premise. -/
theorem append_noOrphan_oom_false_of_writable [RlpTierCHeapPlaced] (ctx : HeapContext)
    (capacity length items : Nat) (s0 sf : State)
    (hfit : TierCHeapResourcesFit ctx (items + 8 * capacity) s0)
    (hphys : physPlusRw sf = physPlusRw s0)
    (hpn : ∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
      MallocngInIntervals ctx.dynamicIvs a)
    (hfrozen : s0.mem.KeepsFrozen sf.mem)
    (hwritable : ∀ a p, s0.mem.perm a = some p → p ≠ Perm.rw → p.w = true →
      sf.mem.perm a = some Perm.rw → MallocngInIntervals ctx.dynamicIvs a)
    (ho : AppendActualNoOrphanOom tchMpl ctx capacity length items s0 sf) : False := by
  rcases ho with ⟨count, _, request, peak, sc, ivs, hcount, hcost, hreq,
    hpeak, _, _, _, henv, _, hno, ho⟩
  have hbounds := appendFailureEnvIvsAt_bounds henv
  have hr : request ≤ tierCMaxRequest (items + 8 * capacity) :=
    Nat.le_trans hreq (appendLoopCapacityBound_request capacity items)
  have hcover := append_mappedCover_of_noOrphan hfit.2.2.1 hno
  refine append_tierC_tight_oom_false_of_cover ctx (items + 8 * capacity) s0 sc sf
    (appendBudgetAfter capacity length ctx.budget count) ivs Syscall.standard request peak
    hfit hcost hcount hbounds.1 hbounds.2.1 hcover hr hpeak
    mallocngSanitizedSvc_standard hphys ?_ ho
  intro delta _ _ hdc
  apply append_rwCover_of_protection hno hdc hpn hfrozen
  intro a p hp hne hw hrw
  have hfinal : (sf.mem.perm a).mapped = true := by rw [hrw]; rfl
  exact append_noOrphan_failure_delta hno hdc a hfinal
    (Or.inr (hwritable a p hp hne hw hrw))

end CaseStudies.AlloyRlp.Proofs
