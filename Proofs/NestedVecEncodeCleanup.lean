module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeResult
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeCleanupHighStable (s0 sf : State) : Prop :=
  sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def nestedEncodeCleanupStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    nestedEncodeCleanupHighStable s0 sf

@[simp, arm64_norm, wp_norm] theorem nestedEncode_child_free_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 1172#64 + (nestedPl15.ρ "free" - nestedPl15.base - 1172#64) =
      nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl15.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedEncode_outer_free_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 1192#64 + (nestedPl15.ρ "free" - nestedPl15.base - 1192#64) =
      nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl15.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Real request for an allocated child. It retains the exact capacity and
pointer fields and reaches the stock free entry with the proper return PC. -/
theorem pure_nestedVec_encode_child_free_request [RlpTierCHeapPlaced] (s0 : State)
    (record data : BitVec 64) (capacity : Nat)
    (hpos : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedPl15.base + 1160#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = record + 8#64) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 21) s0
      ((record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data))
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧
        sf.readReg64 .lr = nestedPl15.base + 1176#64 ∧ nestedEncodeCleanupStable s0 sf)
        ((record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data))) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x19] at hx19
  unfold nestedEncodeCleanupStable nestedEncodeCleanupHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The actual cleanup decrement/advance follows stock free's return. -/
theorem pure_nestedVec_encode_child_free_resume [RlpTierCHeapPlaced] (s0 : State)
    (cursor : BitVec 64) (remaining : Nat) (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl15.base + 1176#64) (hrun : s0.status = .Running)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 remaining)
    (hx19 : s0.readReg64 .x19 = cursor) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if remaining = 1 then 1180#64 else 1160#64)) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x23 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x19 = cursor + 24#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        nestedEncodeCleanupHighStable s0 sf) emp) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x23, Reg.x19] at hx23 hx19
  unfold nestedEncodeCleanupHighStable MallocngProcPreserved
  by_cases hl : remaining = 1
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (remaining - 1) ≠ 0#64 := by bv_arith
    simp only [hl, ↓reduceIte]
    wp_steps
    wp_done

/-- Zero-capacity children skip stock free; their dangling pointer is unread. -/
theorem pure_nestedVec_encode_child_free_empty [RlpTierCHeapPlaced] (s0 : State)
    (record : BitVec 64) (remaining : Nat) (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl15.base + 1160#64) (hrun : s0.status = .Running)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 remaining)
    (hx19 : s0.readReg64 .x19 = record + 8#64) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if remaining = 1 then 1180#64 else 1160#64)) s0
      (record ↦₆₄ 0#64)
      (sepPost (fun sf =>
        sf.readReg64 .x23 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x19 = record + 32#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        nestedEncodeCleanupHighStable s0 sf) (record ↦₆₄ 0#64)) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x23, Reg.x19] at hx23 hx19
  unfold nestedEncodeCleanupHighStable MallocngProcPreserved
  by_cases hl : remaining = 1
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (remaining - 1) ≠ 0#64 := by bv_arith
    simp only [hl, ↓reduceIte]
    wp_steps
    wp_done

/-- Once the child traversal is done, a positive outer capacity requests real
stock free on the original descriptor-array pointer. -/
theorem pure_nestedVec_encode_outer_free_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedPl15.base + 1180#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = data) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 21) s0
      ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 capacity)
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧
        sf.readReg64 .lr = nestedPl15.base + 1196#64 ∧ nestedEncodeCleanupStable s0 sf)
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 capacity)) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x20] at hx20
  unfold nestedEncodeCleanupStable nestedEncodeCleanupHighStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
