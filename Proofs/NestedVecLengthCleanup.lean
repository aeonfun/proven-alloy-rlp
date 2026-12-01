module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthCalls
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedLengthCleanupStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    nestedLengthHighStable s0 sf

@[simp, arm64_norm, wp_norm] theorem nestedLength_child_free_call [RlpTierCHeapPlaced] :
    nestedPl18.base + 200#64 + (nestedPl18.ρ "free" - nestedPl18.base - 200#64) =
      nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl18.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl18, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedLength_outer_free_call [RlpTierCHeapPlaced] :
    nestedPl18.base + 220#64 + (nestedPl18.ρ "free" - nestedPl18.base - 220#64) =
      nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl18.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl18, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- After the length pass, the real cleanup cursor points at the first child
pointer, leaving its capacity immediately before it. -/
theorem nestedVec_length_cleanup_enter [RlpTierCHeapPlaced] (s0 : State) (data : BitVec 64)
    (hpc : s0.pc = nestedPl18.base + 168#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = data) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedPl18.base + 188#64) s0 emp
      (sepPost (fun sf => sf.readReg64 .x22 = data + 8#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.readReg64 .x19 = data ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        nestedLengthHighStable s0 sf) emp) := by
  simp only [Reg.x19] at hx19
  unfold nestedLengthHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Real request for an allocated child. It retains the exact capacity and
pointer fields and reaches the stock free entry with the proper return PC. -/
theorem nestedVec_length_child_free_request [RlpTierCHeapPlaced] (s0 : State)
    (record data : BitVec 64) (capacity : Nat)
    (hpos : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedPl18.base + 188#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = record + 8#64) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedMpl.base 21) s0
      ((record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data))
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧
        sf.readReg64 .lr = nestedPl18.base + 204#64 ∧ nestedLengthCleanupStable s0 sf)
        ((record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data))) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x22] at hx22
  unfold nestedLengthCleanupStable nestedLengthHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The actual cleanup decrement/advance follows stock free's return. -/
theorem nestedVec_length_child_free_resume [RlpTierCHeapPlaced] (s0 : State)
    (cursor : BitVec 64) (remaining : Nat) (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl18.base + 204#64) (hrun : s0.status = .Running)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 remaining)
    (hx22 : s0.readReg64 .x22 = cursor) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if remaining = 1 then 208#64 else 188#64)) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x21 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x22 = cursor + 24#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        nestedLengthHighStable s0 sf) emp) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x21, Reg.x22] at hx21 hx22
  unfold nestedLengthHighStable MallocngProcPreserved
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
theorem nestedVec_length_child_free_empty [RlpTierCHeapPlaced] (s0 : State)
    (record : BitVec 64) (remaining : Nat) (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl18.base + 188#64) (hrun : s0.status = .Running)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 remaining)
    (hx22 : s0.readReg64 .x22 = record + 8#64) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if remaining = 1 then 208#64 else 188#64)) s0
      (record ↦₆₄ 0#64)
      (sepPost (fun sf =>
        sf.readReg64 .x21 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x22 = record + 32#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        nestedLengthHighStable s0 sf) (record ↦₆₄ 0#64)) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x21, Reg.x22] at hx21 hx22
  unfold nestedLengthHighStable MallocngProcPreserved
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
theorem nestedVec_length_outer_free_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedPl18.base + 208#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = data) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedMpl.base 21) s0
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity)
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧
        sf.readReg64 .lr = nestedPl18.base + 224#64 ∧ nestedLengthCleanupStable s0 sf)
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity)) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x19] at hx19
  unfold nestedLengthCleanupStable nestedLengthHighStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
