module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers that survive the decoder's inline item path. The decoded value
uses x25; the frame's saved x25 remains available for the final ABI return. -/
def heapU64ItemStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem heapU64ItemStable_trans {s0 sm sf : State}
    (hm : heapU64ItemStable s0 sm) (hf : heapU64ItemStable sm sf) :
    heapU64ItemStable s0 sf := by
  unfold heapU64ItemStable MallocngProcPreserved at *
  simp_all

/-- The real common store path transfers an arbitrary decoded u64 into its
next eight-byte slot, updates Vec length, and branches on the remaining input.
No allocator, integer-range assumption or byte-width restriction is used. -/
theorem heapVecU64_push [RlpHeapPlaced] (s0 : State)
    (cursor data value : BitVec 64) (capacity length remaining : Nat)
    (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl11.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data) (hx25 : s0.readReg64 .x25 = value) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp cursor data capacity length remaining ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp cursor data capacity (length + 1) remaining ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) := by
  have hoff : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hguard : (BitVec.ofNat 64 remaining == 0#64) = decide (remaining = 0) := by
    by_cases hz : remaining = 0
    · simp [hz]
    · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
      simp [hz, hnz]
  simp only [Reg.x22, Reg.x24, Reg.x25] at hx22 hx24 hx25
  wp_conv_pre => rw [memRegion_eight]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro oldWord
  unfold heapU64LoopLocals heapU64ItemStable MallocngProcPreserved
  by_cases hz : remaining = 0
  all_goals
    simp only [hz, ↓reduceIte, decide_true, decide_false] at hguard ⊢
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
