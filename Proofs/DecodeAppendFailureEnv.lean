module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendProtNone
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorPlacement
public import VerifiedLibraries.Mallocng.Proofs.Accounting
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual allocator environment at a reachable failed call. This is
execution evidence, including its exact current budget and dynamic intervals;
it is neither an allocator premise nor a change to the reviewed contract. -/
def AppendFailureEnv (mpl : MultiPlacement) (peak : Nat) (s : State) : Prop :=
  ∃ γ tp brkStart b ivs, b.peakCount = peak ∧
    s.mem ⊨ MallocngEnv mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)))
      tp brkStart b ivs s

/-- A call-local version which retains the exact ghost budget, before a
loop packages the witness in a count-indexed existential. -/
def AppendFailureEnvAt (mpl : MultiPlacement) (b : MallocngBudget) (s : State) : Prop :=
  ∃ γ tp brkStart ivs, s.mem ⊨ MallocngEnv mallocngIface γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)))
    tp brkStart b ivs s

theorem appendFailureEnvAt_forget {mpl : MultiPlacement} {b : MallocngBudget} {s : State}
    (h : AppendFailureEnvAt mpl b s) : AppendFailureEnv mpl b.peakCount s := by
  rcases h with ⟨γ, tp, brkStart, ivs, hm⟩
  exact ⟨γ, tp, brkStart, b, ivs, rfl, hm⟩

/-- Recover bounded intervals at the exact retained budget, preserving the
actual allocator environment and its source state. -/
theorem appendFailureEnvAt_resources {mpl : MultiPlacement} {b : MallocngBudget} {s : State}
    (h : AppendFailureEnvAt mpl b s) :
    ∃ γ tp brkStart ivs,
      (s.mem ⊨ MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)))
        tp brkStart b ivs s) ∧
      b.liveCost ≤ b.peakCost ∧ b.liveCount ≤ b.peakCount ∧
      ivs.length ≤ 48 + 2 * b.peakCount ∧
      (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
      (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48) := by
  rcases h with ⟨γ, tp, brkStart, ivs, hm⟩
  have hh := Satisfies.of_sep_right hm
  rcases SepProp.satisfies_iff.mp hh with ⟨heap, hheap, _⟩
  have hf := mallocngHeap_footprint_bound γ _ tp brkStart s.brk b ivs heap hheap
  exact ⟨γ, tp, brkStart, ivs, hm, hf.1.1, hf.1.2, hf.2.1⟩

/-- Retain a fact derived from the actual entry spatial precondition in the
OOM branch. Normal execution, postcondition and caller frame are unchanged. -/
theorem append_wp_oom_entry_fact {P : Program} {ret : BitVec 64} {s : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → Prop} {fact : Prop}
    (h : SepWP P ret s pre post (fun sf => ⌜oom sf⌝))
    (hf : ∀ R, (s.mem ⊨ pre ∗ R) → fact) :
    SepWP P ret s pre post (fun sf => ⌜fact ∧ oom sf⌝) := by
  unfold SepWP at h ⊢
  intro R hp
  refine reaches_pc_mono (h R hp) (fun _ _ _ hq => hq) ?_
  intro sf _ ho
  rw [satisfies_pure_sepConj] at ho ⊢
  exact ⟨⟨hf R hp, ho.1⟩, ho.2⟩

/-- Current interval counts, total mapped reserve and individual VA bounds
follow from the concrete failed call's environment, without guessing a heap. -/
theorem appendFailureEnv_bounds {mpl : MultiPlacement} {peak : Nat} {s : State}
    (h : AppendFailureEnv mpl peak s) :
    ∃ (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)), b.peakCount = peak ∧
      b.liveCost ≤ b.peakCost ∧ b.liveCount ≤ b.peakCount ∧
      ivs.length ≤ 48 + 2 * b.peakCount ∧
      (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * b.peakCost ∧
      (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48) := by
  rcases h with ⟨γ, tp, brkStart, b, ivs, hb, hm⟩
  have hh := Satisfies.of_sep_right hm
  rcases SepProp.satisfies_iff.mp hh with ⟨heap, hheap, _⟩
  have hf := mallocngHeap_footprint_bound γ _ tp brkStart s.brk b ivs heap hheap
  exact ⟨b, ivs, hb, hf.1.1, hf.1.2, hf.2.1⟩

end CaseStudies.AlloyRlp.Proofs
