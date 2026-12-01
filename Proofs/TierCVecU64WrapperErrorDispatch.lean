module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64WrapperErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem tierCU64Wrapper_free_call [RlpTierCHeapPlaced] :
    nestedPl12.base + 84#64 + (nestedPl12.ρ "free" - nestedPl12.base - 84#64) = nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl12.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl12, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual Rust error-discriminant extraction, capacity guard, original-pointer
load and stock-free BL. The zero-capacity path skips the call. -/
theorem pure_tierCVecU64_wrapper_error_dispatch [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity index : Nat) (hi : index < 10) (hcap : capacity < 2^64)
    (hpc : s0.pc = nestedPl12.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 64#64) :
    SepWP (nestedPurePC12.rebase nestedPl12.base (fun _ => none))
      (if capacity = 0 then nestedPl12.base + 152#64 else nestedMpl.base 21) s0
      (((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
        ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x21 = BitVec.ofNat 64 index ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU64FinishStable s0 sf ∧
        (capacity ≠ 0 → sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = nestedPl12.base + 88#64))
        (((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index))) := by
  have hs : BitVec.ofNat 64 index + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.fp] at hfp
  unfold heapU64FinishStable MallocngProcPreserved
  by_cases hz : capacity = 0
  · subst capacity
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hn : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
    simp only [hz, ↓reduceIte]
    wp_steps
    wp_done

/-- Actual continuation after the stock free returns. -/
theorem pure_tierCVecU64_wrapper_after_free [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl12.base + 88#64) (hrun : s0.status = .Running) :
    SepWP (nestedPurePC12.rebase nestedPl12.base (fun _ => none))
      (nestedPl12.base + 152#64) s0 emp (sepPost (fun sf => sf = s0.setPC (nestedPl12.base + 152#64)) emp) := by
  wp_steps
  wp_done

/-- The free-return branch and complete error epilogue remain allocation-free. -/
theorem pure_tierCVecU64_wrapper_freed_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = nestedPl12.base + 88#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 index)
    (hstable : heapU64FinishStable entry s0) :
    SepWP (nestedPurePC12.rebase nestedPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 64 ∗ tierCU64WrapperSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)) := by
  have hb := pure_tierCVecU64_wrapper_after_free s0 hpc hrun
  refine SepWP.bind_sepPost hb (F := _)
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hsm
  subst sm
  simpa only [emp_sepConj, State.setPC, MallocngProcPreserved] using
    pure_tierCVecU64_wrapper_error_return entry (s0.setPC (nestedPl12.base + 152#64)) out index hi
      hpcm hrunm hsp hx19 hx21 hstable

end CaseStudies.AlloyRlp.Proofs
