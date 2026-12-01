/-
Copyright 2026 Google LLC
All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0").
Derived from VerifiedLibraries/Mallocng/Proofs/PlacedNontrivialFreeStage1.lean.
-/
module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCNfMpl [RlpTierCHeapPlaced] := nestedMpl
gen_block_fetches tierCNf 23 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 300 rebase rho sub [0 → 1196]

theorem isAligned_w32_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    MemWidth.isAligned .W32 a = true := by
  unfold MemWidth.isAligned
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]; change a.toNat &&& (2 ^ 2 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact h

theorem step_stxr32_either_perm_next {prog : Program} {target_pc pc pc_next ea : BitVec 64}
    {s : State} {F : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {v0 val : BitVec 32} {rel : Bool} {rs rn rt : Reg}
    (hpc : s.pc = pc) (hnext_pc : pc + 4#64 = pc_next) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.stxr .W32 rel rs rn rt))
    (hsp : checkRegSPAligned s rn = true) (haddr : s.readReg64 rn = ea)
    (halign : MemWidth.isAligned .W32 ea = true) (hval : s.readReg32 rt = val)
    (hok : s.exclWillFail = false → ∀ m' : Memory, m'.perm = s.mem.perm → s.mem.KeepsFrozen m' →
      SepWP prog target_pc (((s.stepExclOracle.writeReg .W32 rs 0#64).setPC pc_next).setMem m')
        ((ea ↦₃₂ val) ∗ F) post oom)
    (hfail : s.exclWillFail = true →
      SepWP prog target_pc ((s.stepExclOracle.writeReg .W32 rs 1#64).setPC pc_next)
        ((ea ↦₃₂ v0) ∗ F) post oom) :
    SepWP prog target_pc s ((ea ↦₃₂ v0) ∗ F) post oom := by
  subst hnext_pc
  exact step_stxr32_either_perm hpc hrun hfetch hsp haddr halign hval hok hfail

/-- Original atomic freed-mask update, with arbitrary finite exclusive failures.
The exact physical capacity survives every retry and the successful store. -/
theorem sepWP_nf_or32_loop_478 [RlpTierCHeapPlaced]
    {b : BitVec 64} (hb : b = tierCNfPl23.base) {ea : BitVec 64} {oldVal self32 : BitVec 32}
    (hAlign : MemWidth.isAligned .W32 ea = true)
    {Rest : SepProp} {s0 : State} {oom : State → SepProp} :
    ∀ (n : Nat) (s : State),
      s.exclFails.length < n →
      s.pc = b + 0x478#64 →
      s.status = .Running →
      s.readReg64 .x2 = ea →
      s.readReg32 .x1 = self32 →
      MallocngProcPreserved s0 s →
      Cs21Preserved s0 s →
      SepWP (tierCNfPC23.rebase b (fun _ => none)) (b + 0x490#64) s
        ((ea ↦₃₂ oldVal) ∗ Rest)
        (fun s1 P1 =>
          s1.sp = s.sp ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
          MallocngProcPreserved s0 s1 ∧ Cs21Preserved s0 s1 ∧
          s1.readReg64 .x0 = 0#64 ∧ s1.readReg64 .x1 = 0#64 ∧
          (P1 ⊢ (ea ↦₃₂ (oldVal ||| self32)) ∗ Rest) ∧
          s1.physMemAvail = s.physMemAvail)
        oom := by
  intro n; induction n with
  | zero => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    subst b
    intro s hlt hpc hrun hx2 hx1 hProc hcs
    wp_steps 2
    refine step_stxr32_either_perm_next (pc := tierCNfPl23.base + 0x480#64) (pc_next := tierCNfPl23.base + 0x484#64)
      (ea := ea) (val := self32 ||| oldVal)
      (by simp [arm64_norm]) (by rw [BitVec.add_assoc]; rfl)
      (by simp [arm64_norm, hrun]) (by wp_close_fetch_cl)
      (by simp [arm64_norm]) (by simpa [arm64_norm] using hx2) hAlign
      (by simp [arm64_norm]; rw [show BitVec.setWidth 32 (s.readReg64 (.gpr 1#5)) = self32 by simpa [arm64_norm] using hx1])
      (fun _ m' hm' _ => ?_) (fun hfail => ?_)
    · wp_step; wp_step; wp_step
      refine SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
        ⟨by simp [arm64_norm],
         by simp [arm64_norm],
         by simpa [arm64_norm, State.stepExclOracle] using hm',
         ?_, ?_, by simp [arm64_norm], by simp [arm64_norm],
         (by rw [BitVec.or_comm]; exact Entails.refl _),
         (by simp [arm64_norm, State.stepExclOracle])⟩
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hProc
        exact ⟨by simpa [State.stepExclOracle] using f1,
               by simpa [State.stepExclOracle] using f2,
               by simpa [State.stepExclOracle] using f3,
               by simpa [State.stepExclOracle] using f4,
               by simpa [State.stepExclOracle] using f5,
               by simpa [State.stepExclOracle] using f6,
               by simpa [State.stepExclOracle] using f7⟩
      · obtain ⟨c21, c22, c23, c24, c25, c26, c27, c28, cv⟩ := hcs
        exact ⟨by simpa [arm64_norm, State.stepExclOracle] using c21,
               by simpa [arm64_norm, State.stepExclOracle] using c22,
               by simpa [arm64_norm, State.stepExclOracle] using c23,
               by simpa [arm64_norm, State.stepExclOracle] using c24,
               by simpa [arm64_norm, State.stepExclOracle] using c25,
               by simpa [arm64_norm, State.stepExclOracle] using c26,
               by simpa [arm64_norm, State.stepExclOracle] using c27,
               by simpa [arm64_norm, State.stepExclOracle] using c28,
               by simpa [calleeSavedVRegs, State.stepExclOracle] using cv⟩
    · wp_step
      have hTailLt : s.exclFails.tail.length < n := exclFails_tail_lt_free hlt hfail
      refine SepWP.mono (ih _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        fun s1 P1 _ _ hpost =>
          ⟨by simpa [arm64_norm, State.stepExclOracle] using hpost.1,
           by simpa [arm64_norm, State.stepExclOracle] using hpost.2.1,
           by simpa [arm64_norm, State.stepExclOracle] using hpost.2.2.1,
           hpost.2.2.2⟩
      · simpa [arm64_norm, State.stepExclOracle] using hTailLt
      · simp [arm64_norm]
      · simp [arm64_norm, hrun]
      · simpa [arm64_norm] using hx2
      · simpa [arm64_norm] using hx1
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hProc
        exact ⟨by simpa [State.stepExclOracle] using f1,
               by simpa [State.stepExclOracle] using f2,
               by simpa [State.stepExclOracle] using f3,
               by simpa [State.stepExclOracle] using f4,
               by simpa [State.stepExclOracle] using f5,
               by simpa [State.stepExclOracle] using f6,
               by simpa [State.stepExclOracle] using f7⟩
      · obtain ⟨c21, c22, c23, c24, c25, c26, c27, c28, cv⟩ := hcs
        exact ⟨by simpa [arm64_norm, State.stepExclOracle] using c21,
               by simpa [arm64_norm, State.stepExclOracle] using c22,
               by simpa [arm64_norm, State.stepExclOracle] using c23,
               by simpa [arm64_norm, State.stepExclOracle] using c24,
               by simpa [arm64_norm, State.stepExclOracle] using c25,
               by simpa [arm64_norm, State.stepExclOracle] using c26,
               by simpa [arm64_norm, State.stepExclOracle] using c27,
               by simpa [arm64_norm, State.stepExclOracle] using c28,
               by simpa [calleeSavedVRegs, State.stepExclOracle] using cv⟩


end CaseStudies.AlloyRlp.Proofs.TierCFree
