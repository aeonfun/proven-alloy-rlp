module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotBounces
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Real acquire/release exclusive retry loop. Termination follows from the
finite actual failure oracle; both failed and successful stores preserve
permissions and physical budget. -/
theorem raw_slot_stxr_loop [RlpRawPlaced]
    :
    ∀ (k : Nat) (s : State) (ea : BitVec 64) (oldVal newVal : BitVec 32) (Frame : SepProp),
      s.exclFails.length < k →
      s.pc = rawPl26.base + allocSlotOff_stxr_loop → s.status = .Running →
      MemWidth.isAligned .W32 ea = true →
      s.readReg64 .x5 = ea →
      s.readReg64 .x1 = BitVec.zeroExtend 64 oldVal →
      s.readReg64 .x4 = BitVec.zeroExtend 64 newVal →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
        (rawPl26.base + allocSlotOff_act_store) s
        (((ea ↦₃₂ oldVal) ∗ Frame))
        (fun sf P_f =>
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧
          (∀ r, r ≠ .x6 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = ((ea ↦₃₂ newVal) ∗ Frame))
        (fun _ => ⌜False⌝) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k ih =>
    intro s ea oldVal newVal Frame hk hpc hrun hAlign hx5 hx1 hx4
    have hFetchStxr : (rawPC26.rebase rawPl26.base (fun _ => none)).fetch
        (rawPl26.base + allocSlotOff_stxr_store) = some (.stxr .W32 true .x6 .x5 .x4) := by
      simpa only [allocSlotOff_stxr_store] using rawPC26_rebase_fetch_0x1d8 rawPl26.base (fun _ => none)
    dsimp only [allocSlotOff_stxr_loop, allocSlotOff_act_store] at hpc ⊢
    wp_steps
    refine step_stxr32_either (pc := rawPl26.base + allocSlotOff_stxr_store) (val := newVal)
      rfl (by simp [hrun])
      hFetchStxr rfl (by simpa using hx5) hAlign
      (by simp [State.readReg32, BitVec.truncate_eq_setWidth, hx4]) ?_ ?_
    · intro _ m' hperm' _
      have hpcNext : rawPl26.base + allocSlotOff_stxr_store + 4#64 = rawPl26.base + allocSlotOff_stxr_after := by
        dsimp [allocSlotOff_stxr_store, allocSlotOff_stxr_after]; bv_omega
      rw [hpcNext]; dsimp only [allocSlotOff_stxr_after]
      wp_steps
      refine SepWP.done rfl (by simp [hrun])
        ⟨by simp [hrun], by simp [State.stepExclOracle, State.writeReg],
         by simp [State.spAligned, State.stepExclOracle, State.writeReg],
         by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, calleeSavedVRegs, State.stepExclOracle, State.writeReg, hperm'],
         by simpa [State.stepExclOracle, State.writeReg] using hperm',
         fun r hr6 => ?_, rfl⟩
      simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
        State.readReg64_stepExclOracle, State.writeReg,
        State.readReg64_writeReg64_ne _ _ _ _ hr6]
    · intro hf
      have hpcNext : rawPl26.base + allocSlotOff_stxr_store + 4#64 = rawPl26.base + allocSlotOff_stxr_after := by
        dsimp [allocSlotOff_stxr_store, allocSlotOff_stxr_after]; bv_omega
      rw [hpcNext]; dsimp only [allocSlotOff_stxr_after]
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_stxr_loop)
        (Mid := fun sj Pj =>
          sj.exclFails.length < k ∧
          sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
          sj.mem.perm = s.mem.perm ∧
          (∀ r, r ≠ .x6 → sj.readReg64 r = s.readReg64 r) ∧
          Pj = ((ea ↦₃₂ oldVal) ∗ Frame)) ?_ ?_
      · dsimp only [allocSlotOff_stxr_loop]
        wp_steps
        have hTailLt : s.exclFails.tail.length < k :=
          exclFails_tail_lt_slot hk (by simpa [State.exclWillFail_eq_headD] using hf)
        refine SepWP.done rfl (by simp [hrun])
          ⟨by simpa [State.stepExclOracle, State.writeReg] using hTailLt,
           by simp [State.stepExclOracle, State.writeReg],
           by simp [State.spAligned, State.stepExclOracle, State.writeReg],
           by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, calleeSavedVRegs, State.stepExclOracle, State.writeReg],
           by simp [State.stepExclOracle, State.writeReg], fun r hr6 => ?_, rfl⟩
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_stepExclOracle, State.writeReg,
          State.readReg64_writeReg64_ne _ _ _ _ hr6]
      · rintro sj Pj hjpc hjrun ⟨hkj, hspj, halj, hpspj, hpermj, hrj, rfl⟩
        refine SepWP.mono (ih sj ea oldVal newVal Frame hkj hjpc hjrun hAlign
          ((hrj .x5 (by decide)).trans hx5)
          ((hrj .x1 (by decide)).trans hx1)
          ((hrj .x4 (by decide)).trans hx4)) ?_
        rintro sf P_f _ _ ⟨hf1, hf2, hf3, hpsp2, hperm2, hr2, hPf⟩
        refine ⟨hf1, hf2.trans hspj, hf3.trans halj, hpspj.trans hpsp2,
          hperm2.trans hpermj, fun r hr6 => (hr2 r hr6).trans (hrj r hr6), hPf⟩


end CaseStudies.AlloyRlp.Proofs.Raw
