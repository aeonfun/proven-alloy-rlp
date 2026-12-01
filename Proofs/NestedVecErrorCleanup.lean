module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorResume

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedDecodeCleanupStable_trans {s0 sm sf : State}
    (hm : nestedDecodeCleanupStable s0 sm) (hf : nestedDecodeCleanupStable sm sf) :
    nestedDecodeCleanupStable s0 sf := by
  unfold nestedDecodeCleanupStable MallocngProcPreserved at *
  simp_all

@[simp, arm64_norm, wp_norm] theorem nestedDecode_child_free_call [RlpTierCHeapPlaced] :
    nestedPl13.base + 520#64 + (nestedPl13.ρ "free" - nestedPl13.base - 520#64) = nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl13.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl13, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedDecode_outer_free_call [RlpTierCHeapPlaced] :
    nestedPl13.base + 288#64 + (nestedPl13.ρ "free" - nestedPl13.base - 288#64) = nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedPl13.ρ "free" = nestedMpl.base 21 := by
    simp [nestedPl13, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The original child's allocation pointer, rather than its length or the
borrowed input cursor, is passed to the actual stock free entry. -/
theorem pure_nestedVec_error_child_free_request [RlpTierCHeapPlaced] (s0 : State)
    (record data : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedPl13.base + 508#64) (hrun : s0.status = .Running)
    (hx21 : s0.readReg64 .x21 = record + 8#64) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedMpl.base 21) s0
      ((record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data))
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = nestedPl13.base + 524#64 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        nestedDecodeCleanupStable s0 sf)
        ((record ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((record + 8#64) ↦₆₄ data))) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x21] at hx21
  unfold nestedDecodeCleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- After free, the actual decoder decrements the remaining child count and
advances exactly one 24-byte Rust descriptor. -/
theorem pure_nestedVec_error_child_free_resume [RlpTierCHeapPlaced] (s0 : State)
    (cursor : BitVec 64) (remaining : Nat) (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 524#64) (hrun : s0.status = .Running)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 remaining)
    (hx21 : s0.readReg64 .x21 = cursor) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 1 then 276#64 else 508#64)) s0 emp
      (sepPost (fun sf => sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x21 = cursor + 24#64 ∧ nestedDecodeCleanupStable s0 sf) emp) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x24, Reg.x21] at hx24 hx21
  unfold nestedDecodeCleanupStable MallocngProcPreserved
  by_cases hl : remaining = 1
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (remaining - 1) ≠ 0#64 := by bv_arith
    simp only [hl, ↓reduceIte]
    wp_steps
    wp_done

/-- A zero-capacity child skips free and never loads its dangling data word. -/
theorem pure_nestedVec_error_child_free_empty [RlpTierCHeapPlaced] (s0 : State)
    (record : BitVec 64) (remaining : Nat) (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 508#64) (hrun : s0.status = .Running)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 remaining)
    (hx21 : s0.readReg64 .x21 = record + 8#64) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 1 then 276#64 else 508#64)) s0 (record ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x24 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x21 = record + 32#64 ∧ nestedDecodeCleanupStable s0 sf) (record ↦₆₄ 0#64)) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x24, Reg.x21] at hx24 hx21
  unfold nestedDecodeCleanupStable MallocngProcPreserved
  by_cases hl : remaining = 1
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (remaining - 1) ≠ 0#64 := by bv_arith
    simp only [hl, ↓reduceIte]
    wp_steps
    wp_done

/-- The outer vector's original pointer reaches real stock free after its
capacity guard, regardless of how far child cleanup advanced its cursor. -/
theorem pure_nestedVec_error_outer_free_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedPl13.base + 276#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = data) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedMpl.base 21) s0
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity)
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = nestedPl13.base + 292#64 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        nestedDecodeCleanupStable s0 sf) ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity)) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x20] at hx20
  unfold nestedDecodeCleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- No outer allocation means that the typed dangling pointer is never freed. -/
theorem pure_nestedVec_error_outer_free_empty [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl13.base + 276#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 292#64) s0
      ((s0.sp + 8#64) ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ nestedDecodeCleanupStable s0 sf)
        ((s0.sp + 8#64) ↦₆₄ 0#64)) := by
  unfold nestedDecodeCleanupStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
