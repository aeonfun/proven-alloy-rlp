module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Push
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def heapU64CleanupStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem heapU64CleanupStable_trans {s0 sm sf : State}
    (hm : heapU64CleanupStable s0 sm) (hf : heapU64CleanupStable sm sf) :
    heapU64CleanupStable s0 sf := by
  unfold heapU64CleanupStable MallocngProcPreserved at *
  simp_all

@[simp, arm64_norm, wp_norm] theorem heapU64Free_call [RlpHeapPlaced] :
    heapPl11.base + 280#64 +
      (heapPl11.ρ "free" - heapPl11.base - 280#64) = heapMpl.base 43 := by
  have hl : lookupBlockSym "free" alloyRlpHeapMultiLib.blocks = some (43, 0) := by decide
  have ha : heapPl11.ρ "free" = heapMpl.base 43 := by
    simp [heapPl11, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Only the Vec's capacity and data words are needed at the free cutpoint;
the slow child's cursor scratch may already have been overwritten. -/
theorem heapVecU64_free_request [RlpHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity : Nat)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hpc : s0.pc = heapPl11.base + 268#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapMpl.base 43) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = heapPl11.base + 284#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ heapU64CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))) := by
  have hn : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  unfold heapU64CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Every table-selected error writes the exact cleared HeapOut and restores
all saved ABI registers and all 144 frame bytes. Allocator resources can be
framed: the epilogue itself neither allocates nor frees. -/
theorem heapVecU64_error_return [RlpHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = heapPl11.base + 284#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 index)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 64 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord 0 0 { error := heapU8ErrorCode index }).map
            UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)) := by
  have ht := heap_table_length
  simp only [Reg.x19, Reg.x20, Reg.x26, Reg.x27, Reg.x28]
    at hx19 hx20 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64SavedRegs
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index
  all_goals
    wp_steps
    rw [heap_record_error _ _ (heapU8ErrorCode_nonzero _ hi),
      memRegion_split s0.sp 64 80 (by decide)]
    unfold heapU8ErrorCode CalleeSavedPreserved MallocngProcPreserved
    wp_done


end CaseStudies.AlloyRlp.Proofs
