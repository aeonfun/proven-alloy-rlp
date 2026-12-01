/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotFullFreed
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotAtomicMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotAtomic 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [460 → 476]

private theorem tierCSlot_step_stxr32_either {prog : Program} {target_pc pc ea : BitVec 64}
    {s : State} {F : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {v0 val : BitVec 32} {rel : Bool} {rs rn rt : Reg}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.stxr .W32 rel rs rn rt))
    (hsp : checkRegSPAligned s rn = true) (haddr : s.readReg64 rn = ea)
    (halign : MemWidth.isAligned .W32 ea = true) (hval : s.readReg32 rt = val)
    (hok : s.exclWillFail = false → ∀ m' : Memory, m'.perm = s.mem.perm → s.mem.KeepsFrozen m' →
      SepWP prog target_pc (((s.stepExclOracle.writeReg .W32 rs 0#64).setPC (pc + 4#64)).setMem m')
        ((ea ↦₃₂ val) ∗ F) post oom)
    (hfail : s.exclWillFail = true →
      SepWP prog target_pc ((s.stepExclOracle.writeReg .W32 rs 1#64).setPC (pc + 4#64))
        ((ea ↦₃₂ v0) ∗ F) post oom) :
    SepWP prog target_pc s ((ea ↦₃₂ v0) ∗ F) post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  have hm' : s.mem ⊨ (ea ↦₃₂ v0) ∗ (F ∗ R) := by rw [← sepConj_assoc]; exact hm
  have hcw := (IsBlock.pointsTo32 ea v0).canWrite (by decide) hm'
  have htrunc : (s.readReg64 rt).truncate 32 = val := hval
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  cases hf : s.exclWillFail
  · have hstep : prog.evalInst (.stxr .W32 rel rs rn rt) s =
        ((s.stepExclOracle.writeReg .W32 rs 0#64).setPC (pc + 4#64)).setMem (s.mem.write32 ea val) := by
      simp only [Program.evalInst, execInstWithSvc, hsp, haddr, halign, hf, htrunc,
        MemWidth.bytes, hcw, Memory.writeSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp [State.stepExclOracle, State.writeReg, State.writeReg64, State.advancePC,
        State.setPC, State.setMem, hpc]
    rw [hstep]
    refine SepWP.to_reaches_pc
      (hok hf _ (Memory.perm_write32 s.mem ea val) (Memory.keepsFrozen_write32 hcw val)) ?_
    rw [sepConj_assoc]
    exact (IsBlock.pointsTo32 ea v0).write32 hm' val
  · have hstep : prog.evalInst (.stxr .W32 rel rs rn rt) s =
        (s.stepExclOracle.writeReg .W32 rs 1#64).setPC (pc + 4#64) := by
      simp only [Program.evalInst, execInstWithSvc, hsp, haddr, halign, hf,
        MemWidth.bytes, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp [State.stepExclOracle, State.writeReg, State.writeReg64, State.advancePC,
        State.setPC, hpc]
    rw [hstep]
    exact SepWP.to_reaches_pc (hfail hf) (by simpa [State.stepExclOracle] using hm)

private theorem tierCSlot_exclFails_tail_lt {s : State} {k : Nat}
    (hk : s.exclFails.length < k + 1) (hf : s.exclWillFail = true) :
    s.exclFails.tail.length < k := by
  cases h : s.exclFails with
  | nil => simp [State.exclWillFail_eq_headD, h] at hf
  | cons _ tl => simp [h] at hk ⊢; omega

private theorem tierCSlot_stxr_loop [RlpTierCHeapPlaced] :
    ∀ (k : Nat) (s : State) (ea : BitVec 64) (oldVal newVal : BitVec 32) (Frame : SepProp),
      s.exclFails.length < k →
      s.pc = tierCSlotAtomicPl26.base + 460#64 → s.status = .Running →
      MemWidth.isAligned .W32 ea = true →
      s.readReg64 .x5 = ea →
      s.readReg64 .x1 = BitVec.zeroExtend 64 oldVal →
      s.readReg64 .x4 = BitVec.zeroExtend 64 newVal →
      SepWP (tierCSlotAtomicPC26.rebase tierCSlotAtomicPl26.base (fun _ => none))
        (tierCSlotAtomicPl26.base + 480#64) s
        (((ea ↦₃₂ oldVal) ∗ Frame))
        (fun sf P_f =>
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
          (∀ r, r ≠ .x6 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = ((ea ↦₃₂ newVal) ∗ Frame))
        (fun _ => ⌜False⌝) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k ih =>
    intro s ea oldVal newVal Frame hk hpc hrun hAlign hx5 hx1 hx4
    have hFetchStxr : (tierCSlotAtomicPC26.rebase tierCSlotAtomicPl26.base (fun _ => none)).fetch
        (tierCSlotAtomicPl26.base + 472#64) = some (.stxr .W32 true .x6 .x5 .x4) := by
      simp only [arm64_norm]
    wp_steps 3
    refine tierCSlot_step_stxr32_either (pc := tierCSlotAtomicPl26.base + 472#64) (val := newVal)
      rfl (by simp [hrun])
      hFetchStxr rfl (by simpa using hx5) hAlign
      (by simp [State.readReg32, BitVec.truncate_eq_setWidth, hx4]) ?_ ?_
    · intro _ m' hperm' _
      have hpcNext : tierCSlotAtomicPl26.base + 472#64 + 4#64 = tierCSlotAtomicPl26.base + 476#64 := by
        bv_omega
      rw [hpcNext]
      wp_step
      refine SepWP.done rfl (by simp [hrun])
        ⟨by simp [hrun], by simp [State.stepExclOracle, State.writeReg],
         by simp [State.spAligned, State.stepExclOracle, State.writeReg],
         by simp [PureStatePres, MallocngProcPreserved, calleeSavedVRegs, State.stepExclOracle, State.writeReg],
         by simpa [State.stepExclOracle, State.writeReg] using hperm',
         by simp [State.stepExclOracle, State.writeReg],
         fun r hr6 => ?_, rfl⟩
      simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
        State.readReg64_stepExclOracle, State.writeReg,
        State.readReg64_writeReg64_ne _ _ _ _ hr6]
    · intro hf
      have hpcNext : tierCSlotAtomicPl26.base + 472#64 + 4#64 = tierCSlotAtomicPl26.base + 476#64 := by
        bv_omega
      rw [hpcNext]
      refine SepWP.seq (mid := tierCSlotAtomicPl26.base + 460#64)
        (Mid := fun sj Pj =>
          sj.exclFails.length < k ∧
          sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ PureStatePres s sj ∧
          sj.mem.perm = s.mem.perm ∧ sj.physMemAvail = s.physMemAvail ∧
          (∀ r, r ≠ .x6 → sj.readReg64 r = s.readReg64 r) ∧
          Pj = ((ea ↦₃₂ oldVal) ∗ Frame)) ?_ ?_
      · wp_step
        have hTailLt : s.exclFails.tail.length < k :=
          tierCSlot_exclFails_tail_lt hk (by simpa [State.exclWillFail_eq_headD] using hf)
        refine SepWP.done rfl (by simp [hrun])
          ⟨by simpa [State.stepExclOracle, State.writeReg] using hTailLt,
           by simp [State.stepExclOracle, State.writeReg],
           by simp [State.spAligned, State.stepExclOracle, State.writeReg],
           by simp [PureStatePres, MallocngProcPreserved, calleeSavedVRegs, State.stepExclOracle, State.writeReg],
           by simp [State.stepExclOracle, State.writeReg],
           by simp [State.stepExclOracle, State.writeReg], fun r hr6 => ?_, rfl⟩
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_stepExclOracle, State.writeReg,
          State.readReg64_writeReg64_ne _ _ _ _ hr6]
      · rintro sj Pj hjpc hjrun ⟨hkj, hspj, halj, hpspj, hpermj, hphysj, hrj, rfl⟩
        refine SepWP.mono (ih sj ea oldVal newVal Frame hkj hjpc hjrun hAlign
          ((hrj .x5 (by decide)).trans hx5)
          ((hrj .x1 (by decide)).trans hx1)
          ((hrj .x4 (by decide)).trans hx4)) ?_
        rintro sf P_f _ _ ⟨hf1, hf2, hf3, hpsp2, hperm2, hphys2, hr2, hPf⟩
        refine ⟨hf1, hf2.trans hspj, hf3.trans halj, hpspj.trans hpsp2,
          hperm2.trans hpermj, hphys2.trans hphysj, fun r hr6 => (hr2 r hr6).trans (hrj r hr6), hPf⟩


/-- Actual LDAXR/CMP/B.NE/STLXR/CBNZ retry loop, for every finite exclusive
failure oracle. No success or empty-oracle premise is needed; the failure list
strictly shortens. Exact physical capacity and all memory permissions survive. -/
theorem tierCAllocatorVm_slot_stxr [RlpTierCHeapPlaced]
    (s : State) (ea : BitVec 64) (oldVal newVal : BitVec 32) (F : SepProp)
    (hpc : s.pc = tierCSlotAtomicPl26.base + 460#64) (hrun : s.status = .Running)
    (hAlign : MemWidth.isAligned .W32 ea = true)
    (h5 : s.readReg64 .x5 = ea) (h1 : s.readReg64 .x1 = BitVec.zeroExtend 64 oldVal)
    (h4 : s.readReg64 .x4 = BitVec.zeroExtend 64 newVal) :
    SepWP (tierCSlotAtomicPC26.rebase tierCSlotAtomicPl26.base (fun _ => none))
      (tierCSlotAtomicPl26.base + 480#64) s ((ea ↦₃₂ oldVal) ∗ F)
      (fun sf Q => sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        (∀ r, r ≠ .x6 → sf.readReg64 r = s.readReg64 r) ∧ Q = ((ea ↦₃₂ newVal) ∗ F)) := by
  exact tierCSlot_stxr_loop (s.exclFails.length + 1) s ea oldVal newVal F (by omega)
    hpc hrun hAlign h5 h1 h4

end CaseStudies.AlloyRlp.Proofs
