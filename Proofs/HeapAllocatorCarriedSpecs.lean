module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols
public import VerifiedLibraries.Mallocng.Proofs.PlacedLibcFreeHelpers

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## The carried allocator's `withCL` combinator and the `withCL` lifter

`withCL` (upstream, `PlacedCode.lean`) conjoins a contract with `⌜CodeLoaded mpl s.mem⌝` for the
*stock* library. The carried table needs the same combinator at its own `CodeLoaded`, so
`heapCarriedWithCL` is the exact transcription with the library swapped. Nothing is weakened: the
pre- and post-conditions are literally upstream's.

`subroutine_ok_withCL_of_cl` (upstream, `PlacedLeavesRuntimeProof.lean`) lifts a
`CodeLoaded`-parameterised family of contracts to the `withCL` form, and `sepWP_mono_cl`
(`PlacedCode.lean`) re-establishes `CodeLoaded` at the return point. Both are transcribed here
against `heapAllocatorCarried.CodeLoaded`; upstream states them with `VerifiedLibraries.mallocngLib`
spelled out, so the only change is that one constant. The proofs are line-for-line upstream's. -/

/-- **The carried block program in `.rebase` shape.** The mirror of `mallocngBlockProg_eq_bXX`,
stated for an explicit instance so callers whose class instance is a local `letI` can still rewrite
with it. -/
theorem heapAllocatorCarried_blockProgram_eq_rebase (inst : HeapAllocatorCarriedPlacement) (i : Nat) :
    heapAllocatorCarried.blockProgram inst.mpl i (fun _ => none) (fun _ => none)
      = (heapCarriedBlockPC i).rebase (inst.mpl.base i) (fun _ => none) := by
  letI := inst
  exact heapCarriedBlockProg_eq i

/-- The carried mirror of `withCL`: the same contract conjoined with `CodeLoaded` for the carried
library rather than the stock one. -/
def heapCarriedWithCL (mpl : MultiPlacement) {α : Type} (spec : Spec α) : Spec α where
  pre x s0 := spec.pre x s0 ∗ ⌜heapAllocatorCarried.CodeLoaded mpl s0.mem⌝
  post x s0 sf := spec.post x s0 sf ∗ ⌜heapAllocatorCarried.CodeLoaded mpl sf.mem⌝
  onPanic := spec.onPanic
  onExit := spec.onExit
  onOom := spec.onOom

/-- The carried mirror of `sepWP_mono_cl`: re-establish `CodeLoaded` for the carried library at the
return point. This is `SepWP.mono_frozen` instantiated at the carried library predicate, which is
kept-frozen by every reachable step exactly as the stock one is. -/
theorem heapCarried_sepWP_mono_cl {prog : Program} {target : BitVec 64} {s : State} {P : SepProp}
    {post post' : State → SepProp → Prop} {oom : State → SepProp} {mpl : MultiPlacement}
    (hcl : heapAllocatorCarried.CodeLoaded mpl s.mem)
    (h : SepWP prog target s P post oom)
    (himp : ∀ sf Pf, sf.pc = target → sf.status = .Running →
      heapAllocatorCarried.CodeLoaded mpl sf.mem → post sf Pf → post' sf Pf) :
    SepWP prog target s P post' oom :=
  SepWP.mono_frozen (fun _ _ h0 hkf => h0.of_keepsFrozen hkf) hcl h himp

/-- The carried mirror of `subroutine_ok_withCL_of_cl`. -/
theorem heapCarriedWithCL_subroutine_ok_of_cl {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {spec : Spec α}
    (h : ∀ m0 : Memory, heapAllocatorCarried.CodeLoaded mpl m0 →
      subroutine_ok prog entry
        { spec with pre := fun x s0 => ⌜s0.mem = m0⌝ ∗ spec.pre x s0 })
    (h_no_panic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_no_exit : ∀ x code s0 sf, spec.onExit x code s0 sf = ⌜False⌝ := by intros; rfl) :
    subroutine_ok prog entry (heapCarriedWithCL mpl spec) := by
  apply subroutine_ok_of_sepWP_init
  intro x R s0 hpc hrun hpre hsp
  have hpre' : s0.mem ⊨ ⌜heapAllocatorCarried.CodeLoaded mpl s0.mem⌝ ∗ (spec.pre x s0 ∗ R) := by
    refine Satisfies.mono ?_ hpre
    dsimp only [heapCarriedWithCL]
    rw [sepConj_comm (spec.pre x s0), sepConj_assoc]
    exact Entails.refl _
  rw [satisfies_pure_sepConj] at hpre'
  obtain ⟨hcl0, hpre0⟩ := hpre'
  have hpre_eq : s0.mem ⊨ (⌜s0.mem = s0.mem⌝ ∗ spec.pre x s0) ∗ R := by
    rw [sepConj_assoc]
    exact (satisfies_pure_sepConj _ _ _).mpr ⟨rfl, hpre0⟩
  refine ⟨⌜s0.mem = s0.mem⌝ ∗ spec.pre x s0, hpre_eq, ?_⟩
  refine heapCarried_sepWP_mono_cl
    (post := fun sf Pf =>
      (sf.mem ⊨ Pf ∗ R → sf.mem ⊨ spec.post x s0 sf ∗ R) ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
    hcl0 ?_ (fun sf Pf _ _ hcl_f ⟨hq, hsp', hcs'⟩ => ⟨fun hm => ?_, hsp', hcs'⟩)
  · refine SepWP.call_subroutine_frame (F := emp) (h s0.mem hcl0) hpc hrun hsp rfl
      (fun R' hm => by simpa [emp_sepConj] using hm)
      (fun R' sf _ hp => by rw [h_no_panic x s0 sf] at hp; exact not_satisfies_false_sepConj hp)
      (fun R' code sf _ he => by rw [h_no_exit x code s0 sf] at he; exact not_satisfies_false_sepConj he)
      (fun sf hpc' hrun' hsp' hcs' =>
        SepWP.done hpc' hrun' ⟨fun hm => by simpa [sepConj_emp] using hm, hsp', hcs'⟩)
      (fun R' sf _ ho => by simpa [heapCarriedWithCL, emp_sepConj] using ho)
  · refine Satisfies.mono ?_ (hq hm)
    dsimp only [heapCarriedWithCL]
    rw [sepConj_assoc]
    exact sepConj_mono_right (Entails.pure_right hcl_f (Entails.refl R))


end CaseStudies.AlloyRlp.Proofs
