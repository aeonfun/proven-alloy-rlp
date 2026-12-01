/-
Copyright 2026 Google LLC
All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0").
Derived from VerifiedLibraries/Mallocng/Proofs/PlacedNontrivialFreeStage1.lean.
-/
module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialAtomic

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev nfStackSaved (sp0 : BitVec 64) (s0 : State) : SepProp :=
  ((sp0 - 32#64) ↦₆₄ s0.readReg64 .x29) ∗ ((sp0 - 24#64) ↦₆₄ s0.readReg64 .x30) ∗
  ((sp0 - 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((sp0 - 8#64) ↦₆₄ s0.readReg64 .x20)

theorem spAligned_sub32 {sp0 : BitVec 64} (h : (sp0 &&& 15#64 == 0#64) = true) :
    ((sp0 - 32#64) &&& 15#64 == 0#64) = true := by
  have h0 : sp0 &&& 15#64 = 0#64 := beq_iff_eq.mp h
  apply beq_iff_eq.mpr; revert h0; bv_bits

theorem stackFrameAt_succ_split (sp0 : BitVec 64) (fuel : Nat) (hFuel : fuel ≤ 6) :
    stackFrameAt sp0 (32 * (fuel + 1)) =
      (stackFrameAt (sp0 - 32#64) (32 * fuel) ∗ cells (sp0 - 32#64) 4) := by
  rw [stackFrameAt_eq_memRegion sp0 (32 * (fuel + 1)),
      stackFrameAt_eq_memRegion (sp0 - 32#64) (32 * fuel)]
  have hAdd : sp0 - BitVec.ofNat 64 (32 * (fuel + 1)) + BitVec.ofNat 64 (32 * fuel) =
      sp0 - 32#64 := by
    rcases (by omega : fuel = 0 ∨ fuel = 1 ∨ fuel = 2 ∨ fuel = 3 ∨ fuel = 4 ∨ fuel = 5 ∨ fuel = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_arith
  have hSub : sp0 - 32#64 - BitVec.ofNat 64 (32 * fuel) =
      sp0 - BitVec.ofNat 64 (32 * (fuel + 1)) := by
    rcases (by omega : fuel = 0 ∨ fuel = 1 ∨ fuel = 2 ∨ fuel = 3 ∨ fuel = 4 ∨ fuel = 5 ∨ fuel = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> bv_arith
  have hSplit := memRegion_split (sp0 - BitVec.ofNat 64 (32 * (fuel + 1))) (32 * fuel) 32 (by omega)
  rw [show 32 * fuel + 32 = 32 * (fuel + 1) by omega, hAdd] at hSplit
  rw [hSplit, hSub, memRegion_cells (sp0 - 32#64) 4 (by decide)]

theorem repack_nfStack (sp0 : BitVec 64) (fuel : Nat) (hFuel : fuel ≤ 6) (s0 : State) :
    (stackFrameAt (sp0 - 32#64) (32 * fuel) ∗ nfStackSaved sp0 s0) ⊢
      stackFrameAt sp0 (32 * (fuel + 1)) := by
  rw [stackFrameAt_succ_split sp0 fuel hFuel]
  dsimp only [nfStackSaved]; cells_unfold; sep_frame

theorem repack_nfStack_rest (sp0 : BitVec 64) (fuel : Nat) (hFuel : fuel ≤ 6) (s0 : State) (R : SepProp) :
    (stackFrameAt (sp0 - 32#64) (32 * fuel) ∗
     ((sp0 - 32#64) ↦₆₄ s0.readReg64 .x29) ∗ ((sp0 - 24#64) ↦₆₄ s0.readReg64 .x30) ∗
     ((sp0 - 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((sp0 - 8#64) ↦₆₄ s0.readReg64 .x20) ∗ R) ⊢
      (stackFrameAt sp0 (32 * (fuel + 1)) ∗ R) := by
  have h : (stackFrameAt (sp0 - 32#64) (32 * fuel) ∗
     ((sp0 - 32#64) ↦₆₄ s0.readReg64 .x29) ∗ ((sp0 - 24#64) ↦₆₄ s0.readReg64 .x30) ∗
     ((sp0 - 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((sp0 - 8#64) ↦₆₄ s0.readReg64 .x20) ∗ R) =
     ((stackFrameAt (sp0 - 32#64) (32 * fuel) ∗ nfStackSaved sp0 s0) ∗ R) := by
    dsimp only [nfStackSaved]; ac_rfl
  rw [h]
  exact sepConj_mono_left (repack_nfStack sp0 fuel hFuel s0)


/-- Actual slow-free saved-frame restores and RET, retaining arbitrary caller resources. -/
theorem nontrivial_epilogue [RlpTierCHeapPlaced]
    {b : BitVec 64} (hb : b = tierCNfPl23.base) {fuel : Nat} (hFuel : fuel ≤ 6)
    {s0 s : State} {oom : State → SepProp}
    (hpc : s.pc = b + 0x490#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 32#64) (hspAl0 : s0.spAligned = true)
    (hProc : MallocngProcPreserved s0 s) (hbrk : s.brk = s0.brk)
    (hperm : s.mem.perm = s0.mem.perm) (hcs : Cs21Preserved s0 s)
    (Rest : SepProp) :
    SepWP (tierCNfPC23.rebase b (fun _ => none)) (s0.readReg64 .lr) s
      (stackFrameAt (s0.sp - 32#64) (32 * fuel) ∗ nfStackSaved s0.sp s0 ∗ Rest)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1)
        (stackFrameAt s0.sp (32 * (fuel + 1)) ∗ Rest)) oom := by
  subst b
  have hspAl : s.spAligned = true := by
    rw [State.spAligned, hsp]; exact spAligned_sub32 (by simpa [State.spAligned] using hspAl0)
  have ha16 : s0.sp - 32#64 + 16#64 = s0.sp - 16#64 := by bv_arith
  have ha24 : s0.sp - 16#64 + 8#64 = s0.sp - 8#64 := by bv_arith
  have ha8  : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_arith
  have ha32 : s0.sp - 32#64 + 32#64 = s0.sp := by bv_arith
  dsimp only [nfStackSaved]
  wp_steps
  refine SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun]) ⟨?_, ?_⟩
  · refine ⟨by simp [arm64_norm], ?_, rfl, hperm, hbrk, hProc,
      by simp [arm64_norm], by simp [arm64_norm]⟩
    obtain ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv⟩ := hcs
    exact ⟨by simp [arm64_norm], by simp [arm64_norm],
      by simpa [arm64_norm] using h21, by simpa [arm64_norm] using h22,
      by simpa [arm64_norm] using h23, by simpa [arm64_norm] using h24,
      by simpa [arm64_norm] using h25, by simpa [arm64_norm] using h26,
      by simpa [arm64_norm] using h27, by simpa [arm64_norm] using h28,
      by simp [arm64_norm], by simpa [calleeSavedVRegs] using hv⟩
  · apply Entails.trans (by sep_entail)
      (repack_nfStack_rest s0.sp fuel hFuel s0 Rest)

end CaseStudies.AlloyRlp.Proofs.TierCFree
