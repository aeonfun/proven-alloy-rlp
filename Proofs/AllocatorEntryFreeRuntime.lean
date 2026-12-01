module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedFetch
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeModel12
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryLoading
public import VerifiedLibraries.Mallocng.Proofs.PlacedLeavesRuntimeProof

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
open TierCFree
open CaseStudies.AlloyRlp.Proofs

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

set_option maxHeartbeats 400000 in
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

/-! ## String Leaves -/


end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
