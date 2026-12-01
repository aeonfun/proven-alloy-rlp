module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSpecs
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs

/-! Cross-block combinators for the carried allocator, adapted from upstream
`PlacedCode`. The library argument changes; execution, frames, and all abnormal
outcomes retain the upstream semantics. No allocator behavior is assumed. -/

def allocatorCarriedBlockProg (mpl : MultiPlacement) (i : Nat) (svc : State → State) : Program :=
  heapAllocatorCarried.blockProgram mpl i (fun _ => none) (fun _ => none) svc

@[simp] theorem externAt_allocatorCarriedBlockProg (mpl : MultiPlacement) (i : Nat)
    (svc : State → State) (pc : BitVec 64) :
    (allocatorCarriedBlockProg mpl i svc).externAt? pc = none :=
  MultiPlacedLib.externAt?_blockProgram_none heapAllocatorCarried mpl i pc

private theorem codeLoaded_allocatorCarriedBlockProg {mpl : MultiPlacement} {j : Nat} {svc : State → State}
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
    (codeLoaded_allocatorCarriedBlockProg (hcl j hj)) h

/-- Transfer a `subroutine_ok` proved on block `j` (`j < 24`) with `heapCarriedWithCL mpl spec` to any
    hook-free caller program `P` with `P.svc = svc` (including `allocatorCarriedBlockProg mpl i svc` and
    `(blkPC_XX.rebase (mbase i) (fun _ => none))`), enabling `wp_call` across blocks. -/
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
    (codeLoaded_allocatorCarriedBlockProg (hcl j hj))
    hpc hrun hsp rfl
    (fun R' hm => by simpa [emp_sepConj] using hm)
    (fun R' sf _ hp => not_satisfies_false_sepConj (h_no_panic x s0 sf ▸ hp))
    (fun R' code sf _ he => not_satisfies_false_sepConj (h_no_exit x code s0 sf ▸ he))
    (fun sf hpc' hrun' hsp' hcs' _ =>
      SepWP.done hpc' hrun' ⟨fun hm => by simpa [sepConj_emp] using hm, hsp', hcs'⟩)
    (fun R' sf _ ho => by simpa [heapCarriedWithCL, emp_sepConj] using ho)

/-- Lift any `subroutine_ok P entry spec` (proved without `heapCarriedWithCL`, e.g. leaf blocks that make no
    cross-block calls) directly to `subroutine_ok P entry (heapCarriedWithCL mpl spec)` via `heapCarried_sepWP_mono_cl`. -/
theorem subroutine_ok_heapCarriedWithCL_of_subroutine_ok {α : Type} {P : Program} {mpl : MultiPlacement}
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

/-- Convenience wrapper combining `subroutine_ok_heapCarriedWithCL_of_subroutine_ok` and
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
    (subroutine_ok_heapCarriedWithCL_of_subroutine_ok hcall h_no_panic h_no_exit)
    hext hsvc h_no_panic h_no_exit


/-- Rebase packaging, specialized to the actual standard supervisor. -/
theorem allocatorCarriedBlock_subOk [HeapAllocatorCarriedPlacement]
    {α : Type} {P : Program} {idx : Nat} {name : String} {spec : Spec α}
    (hprog : allocatorCarriedBlockProg cmpl idx Syscall.standard =
      P.rebase (cbase idx) (fun _ => none))
    (hfn : (P.rebase (cbase idx) (fun _ => none)).fnAddr name = cbase idx)
    (h : ∀ b, CarriedBlkBase idx b →
      subroutine_ok (P.rebase b (fun _ => none))
        ((P.rebase b (fun _ => none)).fnAddr name) spec) :
    subroutine_ok (allocatorCarriedBlockProg cmpl idx Syscall.standard) (cbase idx) spec := by
  have h0 := h (cbase idx) rfl
  rwa [hfn, ← hprog] at h0

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
