module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev appendErrorTableSym := "alloy_rlp_verified:.rodata.rlp_decode_append_u64"

def appendDataRest (mpl : MultiPlacement) : SepProp :=
  sepAll (((alloyRlpTierCHeapMultiLib.data.drop 1).filter fun d =>
    !heapAllocatorSymbols.contains d.sym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d))

theorem append_heap_data (mpl : MultiPlacement) :
    tierCHeapLibraryData mpl =
      pointsToBytesRO (mpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗ appendDataRest mpl := rfl

@[simp, arm64_norm, wp_norm] theorem append_table_address [RlpTierCHeapPlaced] :
    tchPl11.ρ appendErrorTableSym = tchMpl.ρ appendErrorTableSym := by
  have hl : lookupBlockSym appendErrorTableSym alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tchPl11, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

theorem append_table_length : alloyRlpTierCHeapPlacedData0.length = 11 := by decide

def appendWrapperErrorCode (tag : Nat) : Nat :=
  match tag with
  | 0 => 6 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4
  | 5 => 7 | 6 => 8 | 7 => 9 | 8 => 10 | 9 => 5 | _ => 0

/-- Execute the wrapper's real byte jump table and all ten error arms. Error
consumed is always zero; the vector raw parts stay in the frame. -/
theorem appendWrapper_dispatch_error [RlpTierCHeapPlaced] (s0 : State) (tag : Nat)
    (ht : tag ≤ 9) (hpc : s0.pc = tchPl11.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 64#64) :
    SepWP (tchPC11.rebase tchPl11.base (fun _ => none)) (tchPl11.base + 216#64) s0
      (((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (appendWrapperErrorCode tag) ∧
        sf.readReg64 .x8 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗
          pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)) := by
  have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨
      tag = 5 ∨ tag = 6 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9 := by omega
  have htable := append_table_length
  simp only [Reg.fp] at hfp
  rcases hcases with he | he | he | he | he | he | he | he | he | he
  all_goals
    subst tag
    unfold appendWrapperErrorCode CalleeSavedPreserved MallocngProcPreserved
    wp_steps
    wp_done

/-- Success uses the same table at index zero and computes consumed from the
remaining input length, without changing the vector record or its allocation. -/
theorem appendWrapper_dispatch_success [RlpTierCHeapPlaced] (s0 : State) (total remaining : Nat)
    (ht : remaining ≤ total) (hb : total < 2^64)
    (hpc : s0.pc = tchPl11.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total) :
    SepWP (tchPC11.rebase tchPl11.base (fun _ => none)) (tchPl11.base + 216#64) s0
      (((s0.sp + 40#64) ↦₆₄ (-1#64)) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x8 = BitVec.ofNat 64 (total - remaining) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (((s0.sp + 40#64) ↦₆₄ (-1#64)) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
          pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)) := by
  have htable := append_table_length
  have hconsumed : BitVec.ofNat 64 total - BitVec.ofNat 64 remaining =
      BitVec.ofNat 64 (total - remaining) := by bv_arith
  simp only [Reg.fp, Reg.x20] at hfp hx20
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
