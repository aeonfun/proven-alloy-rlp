module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocLoading
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocLoading
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocLoading
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocLoading
public import VerifiedLibraries.Mallocng.Proofs.Internal
import all VerifiedLibraries.Mallocng.Proofs.Internal
public import VerifiedLibraries.Mallocng.Proofs.MemcpySym
import all VerifiedLibraries.Mallocng.Proofs.MemcpySym
public import VerifiedLibraries.Mallocng.Proofs.MemsetSym
import all VerifiedLibraries.Mallocng.Proofs.MemsetSym

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Placed Runtime, Lock, and String Leaf Proofs

Cross-block `heapCarriedWithCL cmpl` combinators, `CodeLoaded`-preserving store tactics, and contracts for the
non-VM `musl` leaf blocks of `heapAllocatorCarried` (`errno_location`, `syscall_ret`,
`vm_wait`, `memcpy`, `memset`, `lock`, and `unlock`), polymorphic over any hook-free caller
`{P : Program}` with `P.svc = Syscall.standard`.
-/

set_option autoImplicit false


open VerifiedLibraries.Mallocng CaseStudies.AlloyRlp.Proofs

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng

/-! ## `heapCarriedWithCL` Entry Combinator and `CodeLoaded`-Preserving Stores -/

/-- Prove `subroutine_ok prog entry (heapCarriedWithCL mpl spec)` from a `subroutine_ok` goal that receives
    `hcl0 : heapAllocatorCarried.CodeLoaded mpl m0` at entry without mentioning
    `CodeLoaded` in `post`. -/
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

theorem hasWords_blk_of_checkSegment [HeapAllocatorCarriedPlacement] {i : Nat} (hi : i < 24)
    {ws : List (BitVec 32)} {R : List RelocEntry}
    (hchk : heapAllocatorCarried.blocks[i].checkSegment 0 ws R = true) :
    (allocatorCarriedBlockProg cmpl i Syscall.standard).hasWords (cbase i)
        (patchRelocs R ws (cbase i) (heapAllocatorCarried.resolve cmpl)) ∧
      ∀ r ∈ R, CodeRelocInRange r.kind
        (cbase i + BitVec.ofNat 64 r.off)
        (addSignedAddr (heapAllocatorCarried.resolve cmpl r.sym) r.addend) := by
  have h := MultiPlacedLib.hasWords_of_checkSegment
    (lib := heapAllocatorCarried) (mpl := cmpl) (i := i)
    (by simpa using hi) (X := fun _ => none) (svc := Syscall.standard)
    HeapAllocatorCarriedPlacement.placeable hchk
  simpa [allocatorCarriedBlockProg, cbase, BitVec.add_zero] using h

theorem hasWords_blk_relocFree [HeapAllocatorCarriedPlacement] {i : Nat} (hi : i < 24)
    {ws : List (BitVec 32)}
    (hchk : heapAllocatorCarried.blocks[i].checkSegment 0 ws [] = true) :
    (allocatorCarriedBlockProg cmpl i Syscall.standard).hasWords (cbase i) ws := by
  have ⟨hw, _⟩ := hasWords_blk_of_checkSegment hi hchk
  simpa [patchRelocs] using hw

theorem step_str64_perm_kf {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rt : Reg} {addr : AddrMode}
    {ea : BitVec 64} {wb : Option (Reg × BitVec 64)} {val : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hfetch : prog.fetch pc = some (.str .X64 rt addr))
    (hsp : checkAddrSPAligned s addr = true) (haddr : evalAddrMode s addr = (ea, wb))
    (hval : s.readReg64 rt = val) (hstore : SepStore64 ea val P P')
    (hexec : (applyWriteback s wb).setPC (pc + 4#64) = s')
    (hnext : ∀ m' : Memory, m'.perm = s.mem.perm → s.mem.KeepsFrozen m' →
      SepWP prog target_pc (s'.setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  let m' := s.mem.write64 ea val
  have hm' : m' ⊨ P' ∗ R := hstore.store hm
  have hcan : s.mem.canWrite ea 8 = true := hstore.writable hm
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hstep : prog.evalInst (.str .X64 rt addr) s = s'.setMem m' := by
    rw [← hexec]
    cases wb <;> simp [Program.evalInst, execInstWithSvc, execStr, Memory.writeSized, applyWriteback,
      State.advancePC, State.setPC, State.setMem, State.writeReg64, hsp, haddr, hval, hcan,
      MemWidth.bytes, hpc, m']
  rw [hstep]
  exact SepWP.to_reaches_pc
    (hnext m' (Memory.perm_write64 _ _ _) (Memory.keepsFrozen_write64 hcan val)) hm'

theorem step_stp64_perm_kf {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P P1 P2 : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rt1 rt2 : Reg} {addr : AddrMode}
    {ea ea2 : BitVec 64} {wb : Option (Reg × BitVec 64)} {v1 v2 : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.stp .W64 rt1 rt2 addr))
    (hsp : checkAddrSPAligned s addr = true) (haddr : evalAddrMode s addr = (ea, wb))
    (hea2 : ea + 8#64 = ea2) (hv1 : s.readReg64 rt1 = v1) (hv2 : s.readReg64 rt2 = v2)
    (hstore1 : SepStore64 ea v1 P P1) (hstore2 : SepStore64 ea2 v2 P1 P2)
    (hexec : (applyWriteback s wb).setPC (pc + 4#64) = s')
    (hnext : ∀ m' : Memory, m'.perm = s.mem.perm → s.mem.KeepsFrozen m' →
      SepWP prog target_pc (s'.setMem m') P2 post oom) :
    SepWP prog target_pc s P post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  let m1 := s.mem.write64 ea v1
  let m2 := m1.write64 ea2 v2
  have hm1 : m1 ⊨ P1 ∗ R := hstore1.store hm
  have hm2 : m2 ⊨ P2 ∗ R := hstore2.store hm1
  have hcan1 : s.mem.canWrite ea 8 = true := hstore1.writable hm
  have hcan2_m1 : m1.canWrite ea2 8 = true := hstore2.writable hm1
  have hcan2 : s.mem.canWrite ea2 8 = true := by
    rwa [Memory.canWrite_congr (Memory.perm_write64 _ _ _)] at hcan2_m1
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hstep : prog.evalInst (.stp .W64 rt1 rt2 addr) s = s'.setMem m2 := by
    rw [← hexec]
    cases wb <;> simp [Program.evalInst, execInstWithSvc, execStp, Memory.writeSized, applyWriteback,
      State.advancePC, State.setPC, State.setMem, State.writeReg64,
      hsp, haddr, hea2, hv1, hv2, hcan1, hcan2, MemWidth.bytes, hpc, m1, m2]
  rw [hstep]
  have hkf : s.mem.KeepsFrozen m2 :=
    (Memory.keepsFrozen_write64 hcan1 v1).trans (Memory.keepsFrozen_write64 hcan2_m1 v2)
  exact SepWP.to_reaches_pc (hnext m2 (by simp [m2, m1]) hkf) hm2

theorem step_str32_perm_kf {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rt : Reg} {addr : AddrMode}
    {ea : BitVec 64} {wb : Option (Reg × BitVec 64)} {val : BitVec 32}
    (hpc : s.pc = pc) (hrun : s.status = .Running) (hfetch : prog.fetch pc = some (.str .W32 rt addr))
    (hsp : checkAddrSPAligned s addr = true) (haddr : evalAddrMode s addr = (ea, wb))
    (hval : s.readReg32 rt = val) (hstore : SepStore32 ea val P P')
    (hexec : (applyWriteback s wb).setPC (pc + 4#64) = s')
    (hnext : ∀ m' : Memory, m'.perm = s.mem.perm → s.mem.KeepsFrozen m' →
      SepWP prog target_pc (s'.setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  let m' := s.mem.write32 ea val
  have htrunc : (s.readReg64 rt).truncate 32 = val := hval
  have hm' : m' ⊨ P' ∗ R := hstore.store hm
  have hcan : s.mem.canWrite ea 4 = true := hstore.writable hm
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hstep : prog.evalInst (.str .W32 rt addr) s = s'.setMem m' := by
    rw [← hexec]
    cases wb <;> simp [Program.evalInst, execInstWithSvc, execStr, Memory.writeSized, applyWriteback,
      State.advancePC, State.setPC, State.setMem, State.writeReg64,
      hsp, haddr, htrunc, hcan, MemWidth.bytes, hpc, m']
  rw [hstep]
  exact SepWP.to_reaches_pc
    (hnext m' (Memory.perm_write32 _ _ _) (Memory.keepsFrozen_write32 hcan val)) hm'

scoped elab "wp_close_fetch_cl" : tactic => ProofLib.closeFetchSubgoal none

scoped macro "wp_stp64_cl" m:ident hm:ident hcl_prev:ident hcl_new:ident : tactic => `(tactic| (
  apply step_stp64_perm_kf; (wp_focus_close wp_norm_lhs); (wp_focus_close wp_norm_lhs); wp_close_fetch_cl
  (wp_focus_close (first | wp_norm_lhs | wp_norm_goal)); (wp_focus_close wp_norm_lhs)
  (wp_focus_close wp_norm_lhs); (wp_focus_close wp_norm_lhs); (wp_focus_close wp_norm_lhs)
  (wp_focus_close wp_sep_access); (wp_focus_close wp_sep_access); (wp_focus_close wp_norm_lhs)
  intro $m:ident $hm:ident _hkf
  have $hcl_new:ident := ($hcl_prev:ident).of_keepsFrozen _hkf; clear _hkf
  try simp only [arm64_norm] at $hm:ident; try wp_norm_state))

scoped macro "wp_str64_cl" m:ident hm:ident hcl_prev:ident hcl_new:ident : tactic => `(tactic| (
  apply step_str64_perm_kf; (wp_focus_close wp_norm_lhs); (wp_focus_close wp_norm_lhs); wp_close_fetch_cl
  (wp_focus_close (first | wp_norm_lhs | wp_norm_goal)); (wp_focus_close wp_norm_lhs)
  (wp_focus_close wp_norm_lhs); (wp_focus_close wp_sep_access); (wp_focus_close wp_norm_lhs)
  intro $m:ident $hm:ident _hkf
  have $hcl_new:ident := ($hcl_prev:ident).of_keepsFrozen _hkf; clear _hkf
  try simp only [arm64_norm] at $hm:ident; try wp_norm_state))

scoped macro "wp_str32_cl" m:ident hm:ident hcl_prev:ident hcl_new:ident : tactic => `(tactic| (
  apply step_str32_perm_kf; (wp_focus_close wp_norm_lhs); (wp_focus_close wp_norm_lhs); wp_close_fetch_cl
  (wp_focus_close (first | wp_norm_lhs | wp_norm_goal)); (wp_focus_close wp_norm_lhs)
  (wp_focus_close wp_norm_lhs); (wp_focus_close wp_sep_access); (wp_focus_close wp_norm_lhs)
  intro $m:ident $hm:ident _hkf
  have $hcl_new:ident := ($hcl_prev:ident).of_keepsFrozen _hkf; clear _hkf
  try simp only [arm64_norm] at $hm:ident; try wp_norm_state))

/-! ## Pure Runtime and Lock Leaves -/

private theorem blk00_errno_perm [HeapAllocatorCarriedPlacement] :
    subroutine_ok (allocatorCarriedBlockProg cmpl 0 Syscall.standard) (cbase 0) {
      pre := fun (_ : Unit) _ => emp
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
         sf.readReg64 .x0 = s0.tpidrEl0 - 0xa4#64⌝
    } := by
  have _hw := hasWords_blk_relocFree (i := 0) (by decide)
    (ws := errnoLocation3Words) (by decide +kernel)
  wp_init x s0; wp_steps; wp_done

theorem placed_errnoLocation_perm_ok [HeapAllocatorCarriedPlacement] {P : Program}
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 0) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) _ => emp
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
         sf.readReg64 .x0 = s0.tpidrEl0 - 0xa4#64⌝
    }) :=
  subroutine_ok_block_to_block_plain (j := 0) (by decide) blk00_errno_perm hext hsvc

private theorem blk00_errno [HeapAllocatorCarriedPlacement] :
    subroutine_ok (allocatorCarriedBlockProg cmpl 0 Syscall.standard) (cbase 0) {
      pre := fun (_ : Unit) _ => emp
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
         sf.readReg64 .x0 = s0.tpidrEl0 - 0xa4#64⌝
    } := by
  have _hw := hasWords_blk_relocFree (i := 0) (by decide)
    (ws := errnoLocation3Words) (by decide +kernel)
  wp_init x s0; wp_steps; wp_done

theorem placed_errnoLocation_ok [HeapAllocatorCarriedPlacement] {P : Program}
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 0) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) _ => emp
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
         sf.readReg64 .x0 = s0.tpidrEl0 - 0xa4#64⌝
    }) :=
  subroutine_ok_block_to_block_plain (j := 0) (by decide) blk00_errno hext hsvc

private theorem blk15_vmWait_perm [HeapAllocatorCarriedPlacement] :
    subroutine_ok (allocatorCarriedBlockProg cmpl 15 Syscall.standard) (cbase 15) {
      pre := fun (_ : Unit) _ => emp
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm⌝
    } := by
  have _hw := hasWords_blk_relocFree (i := 15) (by decide)
    (ws := vmWaitWords) (by decide +kernel)
  wp_init x s0; wp_steps; wp_done

theorem placed_vmWait_perm_ok [HeapAllocatorCarriedPlacement] {P : Program}
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 15) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) _ => emp
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm⌝
    }) :=
  subroutine_ok_block_to_block_plain (j := 15) (by decide) blk15_vmWait_perm hext hsvc

private theorem blk23_unlockNoop [HeapAllocatorCarriedPlacement] (lk : BitVec 64) :
    subroutine_ok (allocatorCarriedBlockProg cmpl 23 Syscall.standard) (cbase 23) {
      pre := fun (_ : Unit) s0 => ⌜s0.readReg64 .x0 = lk⌝ ∗ (lk ↦₃₂ 0#32)
      post := fun _ s0 sf => ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗ (lk ↦₃₂ 0#32)
    } := by
  have _hw := hasWords_blk_relocFree (i := 23) (by decide)
    (ws := unlockFnWords) (by decide +kernel)
  wp_init x s0; subst lk; wp_steps; wp_done

theorem placed_unlockNoop_ok [HeapAllocatorCarriedPlacement] {P : Program} (lk : BitVec 64)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 23) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) s0 => ⌜s0.readReg64 .x0 = lk⌝ ∗ (lk ↦₃₂ 0#32)
      post := fun _ s0 sf => ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗ (lk ↦₃₂ 0#32)
    }) :=
  subroutine_ok_block_to_block_plain (j := 23) (by decide) (blk23_unlockNoop lk) hext hsvc

private theorem blk22_lockNoop [HeapAllocatorCarriedPlacement] (lk : BitVec 64) :
    subroutine_ok (allocatorCarriedBlockProg cmpl 22 Syscall.standard) (cbase 22) {
      pre := fun (_ : Unit) s0 =>
        ⌜s0.readReg64 .x0 = lk⌝ ∗ ((caddrs.libc + 3#64) ↦₈ 0#8)
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗ ((caddrs.libc + 3#64) ↦₈ 0#8)
    } := by
  have ⟨_hw, _hrange⟩ := hasWords_blk_of_checkSegment (i := 22) (by decide)
    (ws := lockFnWords) (R := VerifiedLibraries.mallocng_blk22_lock.relocs) (by decide +kernel)
  wp_init x s0; subst lk; wp_steps; wp_done

theorem placed_lockNoop_ok [HeapAllocatorCarriedPlacement] {P : Program} (lk : BitVec 64)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 22) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) s0 =>
        ⌜s0.readReg64 .x0 = lk⌝ ∗ ((caddrs.libc + 3#64) ↦₈ 0#8)
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗ ((caddrs.libc + 3#64) ↦₈ 0#8)
    }) :=
  subroutine_ok_block_to_block_plain (j := 22) (by decide) (blk22_lockNoop lk) hext hsvc

private theorem condHolds_hi_eq (p : PState) :
    ConditionHolds .HI p = (ConditionHolds .CS p && ConditionHolds .NE p) := by
  cases p; rfl

private theorem cmn_4096_hi (x : BitVec 64) :
    ConditionHolds .HI (addsPState64 x 4096#64) = true ↔ ¬ (x.toNat ≤ 2 ^ 64 - 4096) := by
  rw [condHolds_hi_eq, conditionHolds_cs_addsPState64, conditionHolds_ne_addsPState64]
  have _hx := x.isLt
  have hne : ((x + 4096#64 != 0#64) = true) ↔ x.toNat + 4096 ≠ 2 ^ 64 := by
    rw [bne_iff_ne]
    constructor
    · intro h heq; apply h; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · intro h heq; apply h
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
  rw [Bool.and_eq_true, BitVec.ult_iff_toNat_lt, BitVec.toNat_add, BitVec.toNat_ofNat, hne]
  omega

abbrev PlacedSyscallRetGhost :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32

set_option maxHeartbeats 2000000 in
private theorem blk01_syscallRet_perm [HeapAllocatorCarriedPlacement] :
    subroutine_ok (allocatorCarriedBlockProg cmpl 1 Syscall.standard) (cbase 1) (heapCarriedWithCL cmpl {
      pre := fun (g : PlacedSyscallRetGhost) s0 =>
        ⌜s0.tpidrEl0 = g.1 ∧ s0.readReg64 .x0 = g.2.1⌝ ∗
        ((s0.sp - 32#64) ↦₆₄ g.2.2.1) ∗ ((s0.sp - 24#64) ↦₆₄ g.2.2.2.1) ∗
        ((s0.sp - 16#64) ↦₆₄ g.2.2.2.2.1) ∗ ((s0.sp - 8#64) ↦₆₄ g.2.2.2.2.2.1) ∗
        ((g.1 - 0xa4#64) ↦₃₂ g.2.2.2.2.2.2)
      post := fun g s0 sf =>
        ∃∗ (w0 : BitVec 64), ∃∗ (w1 : BitVec 64), ∃∗ (w2 : BitVec 64), ∃∗ (w3 : BitVec 64),
          ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
           sf.readReg64 .x0 = (if g.2.1.toNat ≤ 2 ^ 64 - 4096 then g.2.1 else BitVec.allOnes 64)⌝ ∗
          ((s0.sp - 32#64) ↦₆₄ w0) ∗ ((s0.sp - 24#64) ↦₆₄ w1) ∗
          ((s0.sp - 16#64) ↦₆₄ w2) ∗ ((s0.sp - 8#64) ↦₆₄ w3) ∗
          ((g.1 - 0xa4#64) ↦₃₂
            (if g.2.1.toNat ≤ 2 ^ 64 - 4096 then g.2.2.2.2.2.2 else 0#32 - g.2.1.truncate 32))
    }) := by
  refine heapCarriedWithCL_subroutine_ok_of_cl fun m0 hcl0 => ?_
  have ⟨_hw, _hrange⟩ := hasWords_blk_of_checkSegment (i := 1) (by decide)
    (ws := syscallRetWords) (R := VerifiedLibraries.mallocng_blk01_syscall_ret.relocs) (by decide +kernel)
  have herr := placed_errnoLocation_perm_ok (P := allocatorCarriedBlockProg cmpl 1 Syscall.standard)
    (by intro pc; simp) rfl
  wp_init g s0
  subst m0
  rcases g with ⟨tp, r, a, b, c, d, ev⟩
  dsimp only at *
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step
  wp_if hcond
  · have hgt : ¬ (r.toNat ≤ 2 ^ 64 - 4096) := (cmn_4096_hi r).mp hcond
    simp only [Reg.x0, hgt, ↓reduceIte]
    wp_step
    wp_call herr
    simp only [MallocngProcPreserved] at *
    have hcl_herr : heapAllocatorCarried.CodeLoaded cmpl _ := ‹_›
    wp_step; wp_step; wp_step
    wp_str32_cl m3 hm3 hcl_herr hcl3
    wp_steps
    have hneg : 0#32 - r.truncate 32 = (-r).truncate 32 := by bv_bits
    have _hperm : m3.perm = s0.mem.perm := Eq.trans hm3 (Eq.trans ‹_› (Eq.trans hm2 hm1))
    simp only [hneg]
    wp_done
  · have hle : r.toNat ≤ 2 ^ 64 - 4096 :=
      Classical.byContradiction fun hn => hcond ((cmn_4096_hi r).mpr hn)
    simp only [Reg.x0, hle, ↓reduceIte]
    wp_steps
    have _hperm : m2.perm = s0.mem.perm := Eq.trans hm2 hm1
    wp_done

theorem placed_syscallRet_perm_ok [HeapAllocatorCarriedPlacement] {P : Program}
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 1) (heapCarriedWithCL cmpl {
      pre := fun (g : PlacedSyscallRetGhost) s0 =>
        ⌜s0.tpidrEl0 = g.1 ∧ s0.readReg64 .x0 = g.2.1⌝ ∗
        ((s0.sp - 32#64) ↦₆₄ g.2.2.1) ∗ ((s0.sp - 24#64) ↦₆₄ g.2.2.2.1) ∗
        ((s0.sp - 16#64) ↦₆₄ g.2.2.2.2.1) ∗ ((s0.sp - 8#64) ↦₆₄ g.2.2.2.2.2.1) ∗
        ((g.1 - 0xa4#64) ↦₃₂ g.2.2.2.2.2.2)
      post := fun g s0 sf =>
        ∃∗ (w0 : BitVec 64), ∃∗ (w1 : BitVec 64), ∃∗ (w2 : BitVec 64), ∃∗ (w3 : BitVec 64),
          ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
           sf.readReg64 .x0 = (if g.2.1.toNat ≤ 2 ^ 64 - 4096 then g.2.1 else BitVec.allOnes 64)⌝ ∗
          ((s0.sp - 32#64) ↦₆₄ w0) ∗ ((s0.sp - 24#64) ↦₆₄ w1) ∗
          ((s0.sp - 16#64) ↦₆₄ w2) ∗ ((s0.sp - 8#64) ↦₆₄ w3) ∗
          ((g.1 - 0xa4#64) ↦₃₂
            (if g.2.1.toNat ≤ 2 ^ 64 - 4096 then g.2.2.2.2.2.2 else 0#32 - g.2.1.truncate 32))
    }) :=
  subroutine_ok_block_to_block (j := 1) (by decide) blk01_syscallRet_perm hext hsvc


end CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
