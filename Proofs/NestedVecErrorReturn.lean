module

public import CaseStudies.AlloyRlp.Proofs.NestedVecReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- The actual outer decoder table is distinct from the Tier B table at
its final ordinal. Only the reachable child-error ordinals are identified. -/
def nestedDecodeErrorCode (index : Nat) : Nat :=
  [6, 3, 1, 2, 4, 7, 8, 9, 10, 5][index]?.getD 0

theorem nestedDecodeErrorCode_nonzero (index : Nat) (hi : index < 10) :
    nestedDecodeErrorCode index ≠ 0 := by
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index <;> decide

theorem nestedDecodeErrorCode_eq_heap (index : Nat) (hi : index < 9) :
    nestedDecodeErrorCode index = heapU8ErrorCode index := by
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h <;> subst index <;> decide

/-- After all actual frees, the real decoder selects the reviewed error code,
clears all four success fields and restores its full160-byte frame and ABI.
No value is assumed for any scratch byte. -/
theorem pure_nestedVec_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = nestedPl13.base + 292#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 80 ∗ nestedVecSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)) := by
  have ht := nested_table_length
  simp only [Reg.x19, Reg.x23, Reg.x27, Reg.x28] at hx19 hx23 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedVecSaved
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index
  all_goals
    wp_steps
    rw [heap_record_error _ _ (nestedDecodeErrorCode_nonzero _ hi), memRegion_split s0.sp 80 80 (by decide)]
    unfold nestedDecodeErrorCode CalleeSavedPreserved MallocngProcPreserved
    rw [memRegion_split (s0.sp + 80#64) 8 72 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64) 8 64 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64) 8 56 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    wp_done

end CaseStudies.AlloyRlp.Proofs
