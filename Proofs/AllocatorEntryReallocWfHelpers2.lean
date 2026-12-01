module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryFreeRuntime
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryFreeRuntime
public import VerifiedLibraries.Mallocng.Proofs.PlacedReallocWfHelpers2
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocWfHelpers2
public import VerifiedLibraries.Mallocng.Proofs.PlacedReallocWfHelpers
import all VerifiedLibraries.Mallocng.Proofs.PlacedReallocWfHelpers
public import VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof
import all VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof
public import VerifiedLibraries.Mallocng.Proofs.MemcpySym
import all VerifiedLibraries.Mallocng.Proofs.MemcpySym

@[expose] public section

set_option maxHeartbeats 2000000

/-!
# Carried permission-preserving memcpy and mremap wrappers

The mremap failure branch preserves the old bytes and mapping; success returns
the exact remapped prefix and zero extension. Pure ownership and well-formedness
lemmas are imported unchanged from the upstream helper modules.
-/

set_option autoImplicit false

section

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Realloc

open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng

local macro "wp_norm_mbase_pc" : tactic =>
  `(tactic| conv in (cbase _ + _ + _) => rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd])

theorem placed_memcpy_perm_ok [HeapAllocatorCarriedPlacement] {P : Program}
    (dst src : BitVec 64) (dstBs srcBs : List (BitVec 8)) (n : Nat)
    (hdstLen : dstBs.length = n) (hsrcLen : srcBs.length = n)
    (hn63 : n ≤ 2 ^ 63)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 20) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) s0 =>
        ⌜s0.readReg64 .x0 = dst ∧ s0.readReg64 .x1 = src ∧ (s0.readReg64 .x2).toNat = n⌝ ∗
        (dst ↦ₛ dstBs) ∗ (src ↦ₛ srcBs)
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
          sf.mem.perm = s0.mem.perm ∧ sf.readReg64 .x0 = dst⌝ ∗
        (dst ↦ₛ srcBs) ∗ (src ↦ₛ srcBs)
    }) := by
  refine subroutine_ok_block_to_block_plain (j := 20) (by decide) ?_ hext hsvc
  have hw := hasWords_blk_relocFree (i := 20) (by decide) (ws := memcpyFnWords) (by decide +kernel)
  have hBvN : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hLift := subroutine_ok_lift_pureWords_process
    (P := allocatorCarriedBlockProg cmpl 20 Syscall.standard)
    (memcpy_pureWords_ok (cbase 20) dst src dstBs srcBs (BitVec.ofNat 64 n)
      (by omega) (by omega) (by omega))
    (memcpy_allInstrs_noSvc_noMsr _)
    hw
    (fun pc => by simp)
    (h_pre_mem := fun _ _ _ => rfl)
    (h_post_mem := fun _ _ _ _ _ => rfl)
  refine subroutine_ok_outcome_intro fun u R s0 hpc hrun hpre hsp => ?_
  have hpre' : s0.mem ⊨
      (⌜s0.readReg64 .x0 = dst ∧ s0.readReg64 .x1 = src ∧ s0.readReg64 .x2 = BitVec.ofNat 64 n⌝ ∗
        (dst ↦ₛ dstBs) ∗ (src ↦ₛ srcBs)) ∗ R := by
    refine Satisfies.mono (sepConj_mono_left ?_) hpre
    refine Entails.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_
    have hx2Eq : s0.readReg64 .x2 = BitVec.ofNat 64 n :=
      BitVec.eq_of_toNat_eq (hx2.trans hBvN.symm)
    exact Entails.pure_right ⟨hx0, hx1, hx2Eq⟩ (Entails.refl _)
  refine hLift.mono_outcome u R s0 hpc hrun hpre' hsp fun sf hout => ?_
  rcases hout with ⟨hret, hcc, hpost⟩ | hp | he | ho
  · refine Or.inl ⟨hret, hcc, ?_⟩
    refine Satisfies.mono (sepConj_mono_left ?_) hpost
    refine Entails.pure_left fun hpf => Entails.pure_left fun ⟨horc, hsym, hx0f⟩ => ?_
    rcases hpf with ⟨hfs, htr, htp, hsig, hbrk, hbrks, hperm⟩
    exact Entails.pure_right ⟨⟨hfs, htr, htp, hbrks, horc, hsym, hsig⟩, hbrk, funext hperm.2, hx0f⟩
      (Entails.refl _)
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr ho))

set_option maxHeartbeats 2000000 in
private theorem blk18_mremap_perm [HeapAllocatorCarriedPlacement]
    (tp oldAddr : BitVec 64) (errnoVal : BitVec 32) (oldBs : List (BitVec 8))
    (oldLen newRawLen : Nat)
    (hbs : oldBs.length = oldLen) (hposOld : 0 < oldLen) (hdvdOld : 4096 ∣ oldLen)
    (hdvdAddr : 4096 ∣ oldAddr.toNat) (holdFit : oldAddr.toNat + oldLen ≤ 2 ^ 48)
    (hposNew : 0 < newRawLen) :
    let newLen := pageAlignUp newRawLen
    subroutine_ok (allocatorCarriedBlockProg cmpl 18 Syscall.standard) (cbase 18) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) s0 =>
        ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = oldAddr ∧
         (s0.readReg64 .x1).toNat = oldLen ∧ (s0.readReg64 .x2).toNat = newRawLen ∧
         s0.readReg32 .x3 = 1#32⌝ ∗
        stackFrame s0 144 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (oldAddr ↦ₛ oldBs) ∗
        memMapped oldAddr oldLen
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗
        stackFrame s0 144 ∗
        if sf.readReg64 .x0 = BitVec.allOnes 64 then
          ⌜sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem⌝ ∗
          ((tp - 0xa4#64) ↦₃₂ 12#32) ∗
          (oldAddr ↦ₛ oldBs) ∗
          memMapped oldAddr oldLen
        else
          ∃∗ newBase : BitVec 64,
            ⌜sf.readReg64 .x0 = newBase ∧ newBase ≠ 0#64 ∧ newBase ≠ BitVec.allOnes 64 ∧
             4096 ∣ newBase.toNat ∧ newBase.toNat + newLen ≤ 2 ^ 48 ∧
             MallocngMappedDelta 1 newLen s0.mem sf.mem ∧
             (∃ m1 : Memory, m1.perm = s0.mem.perm ∧
               sf.mem.perm = (m1.remapRw oldAddr oldLen newBase newLen).perm)⌝ ∗
            ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
            (newBase ↦ₛ (oldBs.take newLen ++ List.replicate (newLen - oldLen) 0#8)) ∗
            memMapped newBase newLen
      onOom := fun _ s0 sf =>
        ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
         sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
         sf.physMemAvail + oldLen < newLen⌝
    }) := by
  intro newLen
  refine heapCarriedWithCL_subroutine_ok_of_cl fun m0 hcl0 => ?_
  have ⟨_hw, _hrange⟩ := hasWords_blk_of_checkSegment (i := 18) (by decide)
    (ws := mremapFnWords) (R := VerifiedLibraries.mallocng_blk18_mremap.relocs) (by decide +kernel)
  have herr := placed_errnoLocation_perm_ok (P := allocatorCarriedBlockProg cmpl 18 Syscall.standard) (by intro pc; simp) rfl
  have hsys := placed_syscallRet_perm_ok (P := allocatorCarriedBlockProg cmpl 18 Syscall.standard) (by intro pc; simp) rfl
  simp only [stackFrame, show (144 : Nat) = 8 * 18 by rfl, memRegion_cells _ 18 (by decide)]; cells_unfold
  wp_init x s0; subst m0 tp oldAddr
  wp_stp64_cl m1 hm1 hcl0 hcl1; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2; wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3; wp_step; wp_step; wp_step
  wp_if hhi
  · wp_step; wp_call herr; simp only [MallocngProcPreserved] at *
    have hcl4 : heapAllocatorCarried.CodeLoaded cmpl _ := ‹_›
    wp_step; wp_step; wp_step; wp_str32_cl m4 hm4 hcl4 hcl5; wp_steps
    simp only [Reg.x0]
    have hperm_fail : m4.perm = s0.mem.perm :=
      Eq.trans hm4 (Eq.trans ‹_› (Eq.trans hm3 (Eq.trans hm2 hm1)))
    have _hdelta : MallocngMappedDelta 0 0 s0.mem _ := mappedDelta_of_perm_eq hperm_fail
    wp_done
  · have hmaxNew : newRawLen ≤ 2 ^ 64 - 4096 := by
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi; omega
    wp_steps
    have hm3Perm : m3.perm = s0.mem.perm := Eq.trans hm3 (Eq.trans hm2 hm1)
    refine SepWP.weaken_pre (P' := ((s0.readReg64 (Reg.gpr 0#5)) ↦ₛ oldBs) ∗
        memMapped (s0.readReg64 (Reg.gpr 0#5)) oldLen ∗ _) (by sep_frame) ?_
    refine step_svc_mremap_tight (oldLen := oldLen) (newRawLen := newRawLen)
      mallocngSvcValid_standard
      (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
      (by simp [arm64_norm]) (by simp [arm64_norm])
      (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 1#5)).toNat = oldLen›)
      (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 2#5)).toNat = newRawLen›)
      (by simp only [arm64_norm]) hbs hposOld hdvdOld hdvdAddr holdFit hposNew hmaxNew ?_ ?_ ?_
    · clear hcl0 hcl1 hcl2
      wp_norm_mbase_pc; wp_step
      wp_call hsys; clear hcl3
      have hnle : ¬ ((-12#64 : BitVec 64).toNat ≤ 2 ^ 64 - 4096) := by decide
      have herr12 : (0#32 - (-12#64 : BitVec 64).truncate 32) = 12#32 := by decide
      simp only [hnle, herr12, MallocngProcPreserved] at *
      wp_steps; simp only [Reg.x0]
      have hperm_e : _ = s0.mem.perm := Eq.trans ‹_› hm3Perm
      have _hdelta : MallocngMappedDelta 0 0 s0.mem _ := mappedDelta_of_perm_eq hperm_e
      wp_done
    · intro newBase hne hdvdNew hfitNew
      clear hcl0 hcl1 hcl2
      wp_norm_mbase_pc; wp_step
      have hcl4 := hcl3.of_keepsFrozen
        (Memory.keepsFrozen_remapRw _ (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase newLen)
      clear hcl3
      wp_call hsys; clear hcl4
      have hnble : newBase.toNat ≤ 2 ^ 64 - 4096 := by omega
      have hnb_ne1 : newBase ≠ BitVec.allOnes 64 := by
        intro he; rw [he] at hfitNew
        have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
        omega
      simp only [hnble, ↓reduceIte, MallocngProcPreserved] at *
      wp_steps; simp only [Reg.x0]; dsimp only [newLen]
      have _hdelta : MallocngMappedDelta 1 (pageAlignUp newRawLen) s0.mem _ :=
        mappedDelta_one_step hm3Perm (mappedDelta_remapRw _ _ oldLen newBase (pageAlignUp newRawLen)) ‹_›
      have _hperm_ex1 : ∃ m1 : Memory, m1.perm = s0.mem.perm ∧
          (m3.remapRw (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase (pageAlignUp newRawLen)).perm =
            (m1.remapRw (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase (pageAlignUp newRawLen)).perm :=
        ⟨m3, hm3Perm, rfl⟩
      have _hperm_ex2 : ∃ m_call : Memory, m_call.perm = s0.mem.perm ∧
          _ = (m_call.remapRw (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase (pageAlignUp newRawLen)).perm :=
        ⟨m3, hm3Perm, ‹_›⟩
      wp_done
    · intro hphys R' hmR
      exact Satisfies.pure_intro
        ⟨rfl, rfl, rfl, hm3Perm, mappedDelta_of_perm_eq hm3Perm, hphys⟩ (Satisfies.drop_left hmR)

theorem placed_mremapWrapper_perm_ok [HeapAllocatorCarriedPlacement] {P : Program}
    (tp oldAddr : BitVec 64) (errnoVal : BitVec 32) (oldBs : List (BitVec 8))
    (oldLen newRawLen : Nat)
    (hbs : oldBs.length = oldLen) (hposOld : 0 < oldLen) (hdvdOld : 4096 ∣ oldLen)
    (hdvdAddr : 4096 ∣ oldAddr.toNat) (holdFit : oldAddr.toNat + oldLen ≤ 2 ^ 48)
    (hposNew : 0 < newRawLen)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    let newLen := pageAlignUp newRawLen
    subroutine_ok P (cbase 18) (heapCarriedWithCL cmpl {
      pre := fun (_ : Unit) s0 =>
        ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = oldAddr ∧
         (s0.readReg64 .x1).toNat = oldLen ∧ (s0.readReg64 .x2).toNat = newRawLen ∧
         s0.readReg32 .x3 = 1#32⌝ ∗
        stackFrame s0 144 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (oldAddr ↦ₛ oldBs) ∗
        memMapped oldAddr oldLen
      post := fun _ s0 sf =>
        ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗
        stackFrame s0 144 ∗
        if sf.readReg64 .x0 = BitVec.allOnes 64 then
          ⌜sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem⌝ ∗
          ((tp - 0xa4#64) ↦₃₂ 12#32) ∗
          (oldAddr ↦ₛ oldBs) ∗
          memMapped oldAddr oldLen
        else
          ∃∗ newBase : BitVec 64,
            ⌜sf.readReg64 .x0 = newBase ∧ newBase ≠ 0#64 ∧ newBase ≠ BitVec.allOnes 64 ∧
             4096 ∣ newBase.toNat ∧ newBase.toNat + newLen ≤ 2 ^ 48 ∧
             MallocngMappedDelta 1 newLen s0.mem sf.mem ∧
             (∃ m1 : Memory, m1.perm = s0.mem.perm ∧
               sf.mem.perm = (m1.remapRw oldAddr oldLen newBase newLen).perm)⌝ ∗
            ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
            (newBase ↦ₛ (oldBs.take newLen ++ List.replicate (newLen - oldLen) 0#8)) ∗
            memMapped newBase newLen
      onOom := fun _ s0 sf =>
        ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
         sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
         sf.physMemAvail + oldLen < newLen⌝
    }) :=
  subroutine_ok_block_to_block (j := 18) (by decide)
    (blk18_mremap_perm tp oldAddr errnoVal oldBs oldLen newRawLen hbs hposOld hdvdOld hdvdAddr holdFit hposNew)
    hext hsvc


end CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Realloc
