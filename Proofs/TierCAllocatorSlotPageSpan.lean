/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotAtomic
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotSpanMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotSpan 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [376 → 400]

/-- Every actual page-span scan iteration refines the terminating pure scan.
Memory, physical capacity and all untouched registers are preserved exactly. -/
theorem tierCAllocatorVm_slot_page_span [RlpTierCHeapPlaced]
    {fuel : Nat} {stride cnt span cntF spanF : BitVec 32}
    (hps : pageSpanSteps stride fuel cnt span = some (cntF, spanF))
    (s : State) (Frame : SepProp)
    (hpc : s.pc = tierCSlotSpanPl26.base + 384#64) (hrun : s.status = .Running)
    (hw6 : s.readReg32 .x6 = stride)
    (hw3 : s.readReg32 .x3 = cnt)
    (hw1 : s.readReg32 .x1 = span) :
    SepWP (tierCSlotSpanPC26.rebase tierCSlotSpanPl26.base (fun _ => none))
      (tierCSlotSpanPl26.base + 404#64) s Frame
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg32 .x3 = cntF ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  induction fuel generalizing cnt span s with
  | zero => simp [pageSpanSteps] at hps
  | succ fuel ih =>
    have hw6' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 6#5)) = stride := hw6
    have hw3' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 3#5)) = cnt := hw3
    have hw1' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 1#5)) = span := hw1
    simp only [pageSpanSteps] at hps
    wp_steps 5
    wp_if hle
    · have hCond : ((stride + span - 1#32) ^^^ span).slt 4096#32 = true := by
        rw [← pageSpan_cond_eq]; exact hle
      simp only [hCond, ↓reduceIte] at hps
      refine SepWP.seq (mid := tierCSlotSpanPl26.base + 384#64)
        (Mid := fun sj Pj =>
          sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ PureStatePres s sj ∧ sj.mem = s.mem ∧ sj.physMemAvail = s.physMemAvail ∧
          sj.readReg32 .x6 = stride ∧ sj.readReg32 .x3 = cnt + 1#32 ∧
          sj.readReg32 .x1 = stride + span ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → sj.readReg64 r = s.readReg64 r) ∧
          Pj = Frame) ?_ ?_
      · wp_steps 2
        refine SepWP.done rfl (by simp [hrun])
          ⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
           by simpa [State.readReg32] using hw6',
           by simp [State.readReg32, BitVec.truncate_eq_setWidth, hw3'],
           by simp [State.readReg32, BitVec.truncate_eq_setWidth],
           fun r r0 r1 r2 r3 => ?_, rfl⟩
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r3,
          State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r2]
      · rintro sj Pj hjpc hjrun ⟨hsp1, hal1, hpsp1, hmem1, hphys1, hj6, hj3, hj1, hr1, rfl⟩
        refine SepWP.mono (ih hps sj hjpc hjrun hj6 hj3 hj1) ?_
        rintro sf P_f _ _ ⟨hf1, hf2, hf3, hpsp2, hmem2, hphys2, hcF, hr2, hPf⟩
        refine ⟨hf1, hf2.trans hsp1, hf3.trans hal1, hpsp1.trans hpsp2, hmem2.trans hmem1, hphys2.trans hphys1, hcF,
          fun r r0 r1 r2 r3 => (hr2 r r0 r1 r2 r3).trans (hr1 r r0 r1 r2 r3), hPf⟩
    · have hCond : ((stride + span - 1#32) ^^^ span).slt 4096#32 = false := by
        rw [← pageSpan_cond_eq]; exact Bool.eq_false_iff.mpr hle
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hps
      rcases hps with ⟨rfl, rfl⟩
      refine SepWP.done rfl (by simp [hrun])
        ⟨by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
         by simpa [State.readReg32] using hw3', fun r r0 r1 r2 r3 => ?_, rfl⟩
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r2]


end CaseStudies.AlloyRlp.Proofs
