module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTerminalOom
public import ProofLib.SepLogic.CFG
import all ProofLib.SepLogic.WP.Defs
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Retain the actual normal execution prefix when composing a call. This
uses the trace already supplied by total correctness, with no new premise. -/
theorem heapVecU8_with_steps {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (h : SepWP P target s0 pre post oom) :
    SepWP P target s0 pre (fun sf Q => Steps P s0 sf ∧ post sf Q) oom := by
  unfold SepWP at h ⊢
  intro R hm
  intro hcl
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with ⟨hpc, hr, Q, hQ, hp⟩ | ho
  · exact Or.inl ⟨hpc, hr, Q, hQ, hs, hp⟩
  · exact Or.inr ho

/-- Spatial-post version used by the generated call-setup compositions. -/
theorem heapVecU8_sepPost_with_steps {P : Program} {target : BitVec 64} {s0 : State}
    {pre Q : SepProp} {φ : State → Prop} {oom : State → SepProp}
    (h : SepWP P target s0 pre (sepPost φ Q) oom) :
    SepWP P target s0 pre (sepPost (fun sf => Steps P s0 sf ∧ φ sf) Q) oom :=
  SepWP.mono (heapVecU8_with_steps h)
    (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)

/-- OOM at a reachable allocator entry, retaining the actual pre-call heap
and its cumulative budget. Pure caller prefixes may be composed freely. -/
def HeapU8GrowthOom (mpl : MultiPlacement) (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (request : Nat) (budget : MallocngBudget)
    (ivsInit : List (BitVec 64 × Nat)) (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    MallocngOomCond Syscall.standard request budget.peakCount sc sf ∧
    ∃ ivs, sc.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs mpl)
      tp brkStart budget ivs sc ∧
      MallocngNoOrphanMappings ivsInit ivs s0.mem sc.mem

theorem heapU8GrowthOom_prefix {mpl : MultiPlacement} {J : MallocngIface}
    {γ : GhostName} {tp brkStart : BitVec 64} {request : Nat} {budget : MallocngBudget}
    {P : Program} {s0 sm sf : State}
    {ivs0 ivsm : List (BitVec 64 × Nat)}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps P s0 sm)
    (hpref : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : HeapU8GrowthOom mpl J γ tp brkStart request budget ivsm sm sf) :
    HeapU8GrowthOom mpl J γ tp brkStart request budget ivs0 s0 sf := by
  rcases ho with ⟨sc, hc, hr, hp, ho, ivs, he, hno⟩
  exact ⟨sc, (heapAllocatorTerminalOom_prefix_steps hn hsvc hs).trans hc, hr, hp, ho, ivs, he, heap_noOrphan_trans hpref hno⟩

theorem heapU8GrowthOom_export {mpl : MultiPlacement} {h : HeapContext}
    {n request : Nat} {budget : MallocngBudget} {s0 sf : State}
    {ivsInit : List (BitVec 64 × Nat)}
    (hreq : request ≤ heapMaxRequest n + MaxAlignedAllocAlign)
    (hpeak : budget.peakCount ≤ heapPeakCount h)
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (ho : HeapU8GrowthOom mpl h.iface h.γ h.tp h.brkStart request budget ivsInit s0 sf) :
    HeapAllocatorTerminalOom mpl h n s0 sf ivsInit := by
  rcases ho with ⟨sc, hs, hr, hp, ho, ivs, he, hno⟩
  exact ⟨sc, request, budget.peakCount, hs, hr, hp, hreq, hpeak, ho,
    budget, ivs, rfl, hcost, he, hno⟩

/-- Keep the true request bound at malloc-only callers. The reviewed
terminal contract still follows, but a tighter execution recheck can retain
this bound instead of first adding realloc's alignment allowance. -/
theorem heapU8GrowthOom_export_exact {mpl : MultiPlacement} {h : HeapContext}
    {n request : Nat} {budget : MallocngBudget} {s0 sf : State}
    {ivsInit : List (BitVec 64 × Nat)}
    (hreq : request ≤ heapMaxRequest n)
    (hpeak : budget.peakCount ≤ heapPeakCount h)
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (ho : HeapU8GrowthOom mpl h.iface h.γ h.tp h.brkStart request budget ivsInit s0 sf) :
    HeapAllocatorTerminalOom mpl h n s0 sf ivsInit :=
  heapU8GrowthOom_export (by omega) hpeak hcost ho

/-- Realloc callers know the bound on the original request before adding
upstream alignment slack to the old growth witness. -/
theorem heapU8GrowthOom_export_realloc {mpl : MultiPlacement} {h : HeapContext}
    {n request : Nat} {budget : MallocngBudget} {s0 sf : State}
    {ivsInit : List (BitVec 64 × Nat)}
    (hreq : request ≤ heapMaxRequest n)
    (hpeak : budget.peakCount ≤ heapPeakCount h)
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (ho : HeapU8GrowthOom mpl h.iface h.γ h.tp h.brkStart
      (request + MaxAlignedAllocAlign) budget ivsInit s0 sf) :
    HeapAllocatorTerminalOom mpl h n s0 sf ivsInit :=
  heapU8GrowthOom_export (Nat.add_le_add_right hreq _) hpeak hcost ho

end CaseStudies.AlloyRlp.Proofs
