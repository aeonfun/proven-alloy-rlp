module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryLoading
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryLoading
public import VerifiedLibraries.Mallocng.Proofs.PlacedCode
import all VerifiedLibraries.Mallocng.Proofs.PlacedCode

@[expose] public section

set_option maxHeartbeats 2000000

set_option autoImplicit false

open VerifiedLibraries.Mallocng CaseStudies.AlloyRlp.Proofs

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs
@[simp, arm64_norm, wp_norm] theorem heapCarriedMpl_eq [HeapAllocatorCarriedPlacement] :
    heapCarriedMpl = cmpl := rfl

/-- Keep the placement equality in the exact shape consumed by relocation pair steps. -/
abbrev MallocImplBlockBase [HeapAllocatorCarriedPlacement] (b : BitVec 64) : Prop :=
  b = heapCarriedPl9.base

abbrev MallocEntryBlockBase [HeapAllocatorCarriedPlacement] (b : BitVec 64) : Prop :=
  b = heapCarriedPl4.base

/-- Convert an internal `heapCarriedWithCL` contract into `heapAllocatorCarried.withCodeLoaded` by dropping
    the postcondition `⌜CodeLoaded mpl sf.mem⌝` copy. -/
theorem withCL_to_withCodeLoaded {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {spec : Spec α}
    (h : subroutine_ok prog entry (heapCarriedWithCL mpl spec)) :
    subroutine_ok prog entry (heapAllocatorCarried.withCodeLoaded mpl spec) := by
  refine subroutine_ok_mono h (fun _ _ _ hp => hp) (fun x R s0 sf hq => ?_)
  refine Satisfies.mono ?_ hq
  dsimp only [heapCarriedWithCL, MultiPlacedLib.withCodeLoaded]
  rw [sepConj_assoc]
  exact sepConj_mono_right (Entails.pure_left fun _ => Entails.refl R)

/-- Split an arbitrary-`oom` `SepWP` proof at `mid` and re-establish
    `heapAllocatorCarried.CodeLoaded mpl sm.mem` across any preceding instructions (including
    `STP`/`STR` memory writes). -/
theorem sepWP_seq_cl {prog : Program} {mid target : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} {mpl : MultiPlacement}
    (hcl : heapAllocatorCarried.CodeLoaded mpl s.mem)
    (h : SepWP prog mid s P
      (fun sm Pm => heapAllocatorCarried.CodeLoaded mpl sm.mem → SepWP prog target sm Pm post oom)
      oom) :
    SepWP prog target s P post oom :=
  SepWP.seq (SepWP.mono_frozen (fun _ _ h0 hkf => h0.of_keepsFrozen hkf) hcl h
    (fun _ _ _ _ hcl_m hcont => hcont hcl_m))
    (fun _ _ _ _ hnext => hnext)

/-- Re-establish `heapAllocatorCarried.CodeLoaded mpl sf.mem` at return (`target`) in an
    arbitrary-`oom` `SepWP` proof from `hcl : heapAllocatorCarried.CodeLoaded mpl s.mem`. -/
theorem heapCarried_sepWP_mono_cl {prog : Program} {target : BitVec 64} {s : State} {P : SepProp}
    {post post' : State → SepProp → Prop} {oom : State → SepProp} {mpl : MultiPlacement}
    (hcl : heapAllocatorCarried.CodeLoaded mpl s.mem)
    (h : SepWP prog target s P post oom)
    (himp : ∀ sf Pf, sf.pc = target → sf.status = .Running →
      heapAllocatorCarried.CodeLoaded mpl sf.mem → post sf Pf → post' sf Pf) :
    SepWP prog target s P post' oom :=
  SepWP.mono_frozen (fun _ _ h0 hkf => h0.of_keepsFrozen hkf) hcl h himp

@[simp] theorem externAt?_mallocngBlockProg (mpl : MultiPlacement) (i : Nat)
    (svc : State → State) (pc : BitVec 64) :
    (allocatorCarriedBlockProg mpl i svc).externAt? pc = none :=
  MultiPlacedLib.externAt?_blockProgram_none heapAllocatorCarried mpl i pc

private theorem codeLoaded_mallocngBlockProg {mpl : MultiPlacement} {j : Nat} {svc : State → State}
    {m : Memory} (h : (heapAllocatorCarried.blockProgram mpl j).CodeLoaded m) :
    (allocatorCarriedBlockProg mpl j svc).CodeLoaded m :=
  Program.CodeLoaded.of_base_code h rfl rfl

/-- Switch an arbitrary-`oom` `SepWP` goal from hook-free program `P` (with `P.svc = svc`) to
    `allocatorCarriedBlockProg mpl j svc` (`j < 24`) using `heapAllocatorCarried.CodeLoaded mpl s.mem`. -/
theorem sepWP_of_other_mallocng_block {P : Program} {mpl : MultiPlacement} {svc : State → State}
    {j : Nat} {target_pc : BitVec 64} {s : State} {Pre : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hj : j < 24) (hcl : heapAllocatorCarried.CodeLoaded mpl s.mem)
    (hext : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = svc)
    (h : SepWP (allocatorCarriedBlockProg mpl j svc) target_pc s Pre post oom) :
    SepWP P target_pc s Pre post oom :=
  SepWP.of_sameHooks (P := P) (Q := allocatorCarriedBlockProg mpl j svc)
    (by intro pc; simp [hext pc])
    (by dsimp [allocatorCarriedBlockProg, MultiPlacedLib.blockProgram, PlacedLib.program]; exact hsvc.symm)
    (codeLoaded_mallocngBlockProg (hcl j hj)) h

/-- Transfer a `subroutine_ok` proved on block `j` (`j < 24`) with `heapCarriedWithCL mpl spec` to any
    hook-free caller program `P` with `P.svc = svc` (including `allocatorCarriedBlockProg mpl i svc` and
    `(blkPC_XX.rebase (cbase i) (fun _ => none))`), enabling `wp_call` across blocks. -/
theorem subroutine_ok_block_to_block {α : Type} {P : Program} {mpl : MultiPlacement}
    {svc : State → State} {j : Nat} {entry : BitVec 64} {spec : Spec α}
    (hj : j < 24)
    (hcall : subroutine_ok (allocatorCarriedBlockProg mpl j svc) entry (heapCarriedWithCL mpl spec))
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = svc := by rfl)
    (h_no_panic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_no_exit : ∀ x code s0 sf, spec.onExit x code s0 sf = ⌜False⌝ := by intros; rfl) :
    subroutine_ok P entry (heapCarriedWithCL mpl spec) := by
  apply subroutine_ok_of_sepWP_init
  intro x R s0 hpc hrun hpre hsp
  have hpre' : s0.mem ⊨ ⌜heapAllocatorCarried.CodeLoaded mpl s0.mem⌝ ∗ (spec.pre x s0 ∗ R) := by
    refine Satisfies.mono ?_ hpre
    dsimp only [heapCarriedWithCL]
    rw [sepConj_comm (spec.pre x s0), sepConj_assoc]
    exact Entails.refl _
  rw [satisfies_pure_sepConj] at hpre'
  have hcl : heapAllocatorCarried.CodeLoaded mpl s0.mem := hpre'.1
  refine ⟨(heapCarriedWithCL mpl spec).pre x s0, hpre, ?_⟩
  refine SepWP.call_subroutine_frame_other (F := emp)
    (P := P) (Q := allocatorCarriedBlockProg mpl j svc)
    hcall
    (by intro pc; simp [hext pc])
    (by dsimp [allocatorCarriedBlockProg, MultiPlacedLib.blockProgram, PlacedLib.program]; exact hsvc.symm)
    (codeLoaded_mallocngBlockProg (hcl j hj))
    hpc hrun hsp rfl
    (fun R' hm => by simpa [emp_sepConj] using hm)
    (fun R' sf _ hp => not_satisfies_false_sepConj (h_no_panic x s0 sf ▸ hp))
    (fun R' code sf _ he => not_satisfies_false_sepConj (h_no_exit x code s0 sf ▸ he))
    (fun sf hpc' hrun' hsp' hcs' _ =>
      SepWP.done hpc' hrun' ⟨fun hm => by simpa [sepConj_emp] using hm, hsp', hcs'⟩)
    (fun R' sf _ ho => by simpa [heapCarriedWithCL, emp_sepConj] using ho)

/-- Lift any `subroutine_ok P entry spec` (proved without `heapCarriedWithCL`, e.g. leaf blocks that make no
    cross-block calls) directly to `subroutine_ok P entry (heapCarriedWithCL mpl spec)` via `heapCarried_sepWP_mono_cl`. -/
theorem subroutine_ok_withCL_of_subroutine_ok {α : Type} {P : Program} {mpl : MultiPlacement}
    {entry : BitVec 64} {spec : Spec α}
    (hcall : subroutine_ok P entry spec)
    (h_no_panic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_no_exit : ∀ x code s0 sf, spec.onExit x code s0 sf = ⌜False⌝ := by intros; rfl) :
    subroutine_ok P entry (heapCarriedWithCL mpl spec) := by
  apply subroutine_ok_of_sepWP_init
  intro x R s0 hpc hrun hpre hsp
  have hpre' : s0.mem ⊨ ⌜heapAllocatorCarried.CodeLoaded mpl s0.mem⌝ ∗ (spec.pre x s0 ∗ R) := by
    refine Satisfies.mono ?_ hpre
    dsimp only [heapCarriedWithCL]
    rw [sepConj_comm (spec.pre x s0), sepConj_assoc]
    exact Entails.refl _
  rw [satisfies_pure_sepConj] at hpre'
  obtain ⟨hcl, hpre0⟩ := hpre'
  refine ⟨spec.pre x s0, hpre0, ?_⟩
  refine heapCarried_sepWP_mono_cl
    (post := fun sf Pf =>
      (sf.mem ⊨ Pf ∗ R → sf.mem ⊨ spec.post x s0 sf ∗ R) ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
    hcl ?_ (fun sf Pf _ _ hcl_f ⟨hq, hsp', hcs'⟩ => ⟨fun hm => ?_, hsp', hcs'⟩)
  · refine SepWP.call_subroutine_frame (F := emp) hcall hpc hrun hsp rfl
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

/-- Convenience wrapper combining `subroutine_ok_withCL_of_subroutine_ok` and
    `subroutine_ok_block_to_block` for leaf blocks `j < 24` proved without `heapCarriedWithCL`. -/
theorem subroutine_ok_block_to_block_plain {α : Type} {P : Program} {mpl : MultiPlacement}
    {svc : State → State} {j : Nat} {entry : BitVec 64} {spec : Spec α}
    (hj : j < 24)
    (hcall : subroutine_ok (allocatorCarriedBlockProg mpl j svc) entry spec)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = svc := by rfl)
    (h_no_panic : ∀ x s0 sf, spec.onPanic x s0 sf = ⌜False⌝ := by intros; rfl)
    (h_no_exit : ∀ x code s0 sf, spec.onExit x code s0 sf = ⌜False⌝ := by intros; rfl) :
    subroutine_ok P entry (heapCarriedWithCL mpl spec) :=
  subroutine_ok_block_to_block hj
    (subroutine_ok_withCL_of_subroutine_ok hcall h_no_panic h_no_exit)
    hext hsvc h_no_panic h_no_exit

/-- Reducible abbreviation for `b = cbase idx` that is not syntactically an `Eq`, preventing
    `wp_steps`'s state simplifier from rewriting `b` in `b + off#64` PCs while allowing
    `tryPairStepHook` to discharge `b = cbase idx` by reducible `assumption`. -/
abbrev CarriedBlkBase (idx : Nat) [HeapAllocatorCarriedPlacement] (b : BitVec 64) : Prop := b = cbase idx

theorem mbase_blk_of (idx : Nat) [HeapAllocatorCarriedPlacement] : CarriedBlkBase idx (cbase idx) := rfl

/-- Lift a `subroutine_ok` proof quantified over `(b : BitVec 64) (hb : CarriedBlkBase idx b)` on
    `P.rebase b (fun _ => none)` (`P = blkPC_bXX`) to `allocatorCarriedBlockProg cmpl idx Syscall.standard`. -/
theorem mallocngBlock_subOk [HeapAllocatorCarriedPlacement] {α : Type} {P : Program}
    {idx : Nat} {name : String} {spec : Spec α}
    (hprog : allocatorCarriedBlockProg cmpl idx Syscall.standard = P.rebase (cbase idx) (fun _ => none))
    (hfn : (P.rebase (cbase idx) (fun _ => none)).fnAddr name = cbase idx)
    (h : ∀ (b : BitVec 64), CarriedBlkBase idx b →
      subroutine_ok (P.rebase b (fun _ => none))
        ((P.rebase b (fun _ => none)).fnAddr name) spec) :
    subroutine_ok (allocatorCarriedBlockProg cmpl idx Syscall.standard) (cbase idx) spec := by
  have h0 := h (cbase idx) rfl
  rwa [hfn, ← hprog] at h0

theorem mallocngBlockProg_eq_b04 [HeapAllocatorCarriedPlacement] :
    allocatorCarriedBlockProg cmpl 4 Syscall.standard = (heapCarriedPC4).rebase (cbase 4) (fun _ => none) := rfl

theorem mallocngBlockProg_eq_b09 [HeapAllocatorCarriedPlacement] :
    allocatorCarriedBlockProg cmpl 9 Syscall.standard = (heapCarriedPC9).rebase (cbase 9) (fun _ => none) := rfl

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
