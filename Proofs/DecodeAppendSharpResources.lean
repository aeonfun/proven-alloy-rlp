module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpProtected
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendTierCResources
import all Arm64.Trusted.ISA.Memory

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual failed request now fits the reviewed ceiling without adding
realloc alignment slack, for every existing capacity and every input length. -/
theorem append_sharp_request_reviewed {mpl : MultiPlacement} {capacity length peak : Nat}
    {s0 sf : State}
    (h : AppendActualSharpOom mpl (8 * appendLoopCapacityBound capacity length) peak s0 sf) :
    AppendActualSharpOom mpl (tierCMaxRequest (length + 8 * capacity)) peak s0 sf := by
  rcases h with ⟨request, count, sc, hr, hp, hs, hrun, hc, he, ho⟩
  exact ⟨request, count, sc,
    Nat.le_trans hr (appendLoopCapacityBound_request capacity length), hp, hs, hrun, hc, he, ho⟩

theorem append_tierC_tightTotal_le (h : HeapContext) (n request peak : Nat)
    (hr : request ≤ tierCMaxRequest n) (hp : peak ≤ tierCPeakCount h n) :
    MallocngTightTotalBound request peak ≤ tierCStepReserve h n := by
  have he : MallocngTightTotalBound request peak = MallocngTightStepBound request peak := by
    rw [MallocngTightTotalBound_eq, MallocngTightStepBound_eq]
  rw [he]
  exact Nat.le_trans (MallocngTightStepBound_le_stepBound request peak)
    (append_tierC_stepBound_le h n request peak hr hp)

/-- The successful prefix's no-orphan cover extends through the final tight
failure delta. No permission-upgrade hypothesis is needed for mapped cover. -/
theorem append_noOrphan_failure_delta {initial before after : Memory}
    {ivs0 ivs delta : List (BitVec 64 × Nat)}
    (hn : MallocngNoOrphanMappings ivs0 ivs initial before)
    (hd : ∀ a, (after.perm a).mapped = true →
      (before.perm a).mapped = true ∨ MallocngInIntervals delta a) :
    MallocngNoOrphanMappings ivs0 (ivs ++ delta) initial after := by
  intro a hm hi
  rcases hd a hm with hb | ⟨iv, hiv, hin⟩
  · obtain ⟨iv, hiv, hin⟩ := hn a hb hi
    exact ⟨iv, List.mem_append_left _ hiv, hin⟩
  · exact ⟨iv, List.mem_append_right _ hiv, hin⟩

/-- Arbitrary normalized mapped permissions fall into these three cases once
RW has been excluded. The writable case includes all noncanonical W/WX/RWX
permissions and is deliberately retained as an execution obligation. -/
theorem append_nonRw_permission_cases {m : Memory} {a : BitVec 64} {p : Perm}
    (hp : m.perm a = some p) (hn : p ≠ Perm.rw) :
    p = Perm.protNone ∨ p.frozen = true ∨ p.w = true := by
  have hnorm := Memory.perm_map_rwx m a
  rw [hp] at hnorm
  have he : p.rwx = p := Option.some.inj hnorm
  cases p with
  | mk r w x lf an =>
    cases r <;> cases w <;> cases x <;>
      simp_all [Perm.rwx, Perm.rw, Perm.protNone, Perm.frozen]

/-- Entry PROT_NONE protection and actual frozen-memory preservation discharge
all initially non-writable promotions. The residual obligation concerns only
noncanonical writable permissions; no canonical-memory restriction is imposed.
No-orphan accounting charges promotions and new mappings to current intervals. -/
theorem append_rwCover_of_protection {initial before after : Memory}
    {ivs0 ivs delta : List (BitVec 64 × Nat)}
    (hn : MallocngNoOrphanMappings ivs0 ivs initial before)
    (hd : ∀ a, (after.perm a).mapped = true →
      (before.perm a).mapped = true ∨ MallocngInIntervals delta a)
    (hpn : ∀ a, initial.perm a = some Perm.protNone → after.perm a = some Perm.rw →
      MallocngInIntervals ivs0 a)
    (hf : initial.KeepsFrozen after)
    (hw : ∀ a p, initial.perm a = some p → p ≠ Perm.rw → p.w = true →
      after.perm a = some Perm.rw → MallocngInIntervals (ivs ++ delta) a) :
    HeapRwCover initial after (ivs ++ delta) := by
  have hno := append_noOrphan_failure_delta hn hd
  intro a hr
  have hm : (after.perm a).mapped = true := by rw [hr]; rfl
  cases hp : initial.perm a with
  | none => exact Or.inr (hno a hm (Or.inl (by rw [hp]; rfl)))
  | some p =>
    by_cases he : p = Perm.rw
    · exact Or.inl (congrArg some he)
    · apply Or.inr
      rcases append_nonRw_permission_cases hp he with hnone | hfr | hwr
      · subst p
        exact hno a hm (Or.inr (hpn a hp hr))
      · have hfr' : (initial.perm a).frozen = true := by rw [hp]; exact hfr
        have hpf := (hf a hfr').2.1
        rw [hp, hr] at hpf
        exact False.elim (he (Option.some.inj hpf).symm)
      · exact hw a p hp he hwr hr

/-- The complete numeric OOM discharge at a true-size failing call. Remaining
inputs describe its current bounded heap and the actual execution's RW cover;
they are internal obligations, not additional decoder preconditions. The tight
joint delta/refused-request bound is used exactly once. -/
theorem append_tierC_tight_oom_false_of_cover (h : HeapContext) (n : Nat)
    (sInit sc sf : State) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (svc : State → State) (request peak : Nat)
    (hfit : TierCHeapResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hlen : ivs.length ≤ 48 + 2 * b.peakCount)
    (hsum : (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost)
    (hmapped : ∀ a, (sc.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hreq : request ≤ tierCMaxRequest n) (hpeak : peak ≤ tierCPeakCount h n)
    (hsan : MallocngSanitizedSvc svc) (hphys : physPlusRw sf = physPlusRw sInit)
    (hcover : ∀ delta : List (BitVec 64 × Nat), delta.length ≤ 16 →
      (delta.map Prod.snd).sum ≤ MallocngTightStepBound request peak →
      (∀ a, (sf.mem.perm a).mapped = true →
        (sc.mem.perm a).mapped = true ∨ MallocngInIntervals delta a) →
      HeapRwCover sInit.mem sf.mem (ivs ++ delta))
    (ho : MallocngTightOomCond svc request peak sc sf) : False := by
  rcases ho with ⟨_, _, _, delta, hdl, hds, hdc, hogap⟩
  obtain ⟨sz, hs, ha, hb, hjoint, hfail⟩ := hogap hsan
  have hstep := MallocngTightStepBound_le_stepBound request peak
  have hd : MallocngMappedDelta 16 (MallocngStepBound request peak) sc.mem sf.mem :=
    ⟨delta, hdl, Nat.le_trans hds hstep, hdc⟩
  have hgap := append_tierC_resources_gap h n sInit sc sf b ivs request peak sz hfit
    hcost hcount hlen hsum hmapped hreq hpeak hd hs ha (Nat.le_trans hb hstep)
  have hshort : sf.physMemAvail < sz := hfail.resolve_left (not_not_intro hgap)
  have hrw := heap_rwBytes_le_of_cover sInit.mem sf.mem (ivs ++ delta)
    (hcover delta hdl hds hdc)
  simp only [List.map_append, List.sum_append] at hrw
  have htotal := append_tierC_tightTotal_le h n request peak hreq hpeak
  have hcharge := Nat.mul_le_mul_left MallocngLinearFactor hcost
  have hreserve := hfit.2.1
  unfold physPlusRw at hphys
  unfold tierCMappedReserve at hreserve
  omega

end CaseStudies.AlloyRlp.Proofs
