module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Push
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem heapU64Grow_call [RlpHeapPlaced] :
    heapPl11.base + 660#64 +
      (heapPl11.ρ "<alloc::raw_vec::RawVec<u64>>::grow_one" -
        heapPl11.base - 660#64) = heapPl7.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVec<u64>>::grow_one"
      alloyRlpHeapMultiLib.blocks = some (7, 0) := by decide
  have ha : heapPl11.ρ "<alloc::raw_vec::RawVec<u64>>::grow_one" = heapPl7.base := by
    simp [heapPl11, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl7]
  rw [ha]
  bv_arith

/-- The decoder passes its actual RawVec stack cells to grow_one. -/
theorem heapVecU64_grow_call [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl11.base + 656#64) (hrun : s0.status = .Running) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) heapPl7.base s0 emp
      (sepPost (fun sf => sf = (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
        (heapPl11.base + 664#64)).setPC heapPl7.base)) emp) := by
  wp_steps
  wp_done

/-- After growth the actual decoder reloads the new data pointer, restores
its total-input register and stores the already decoded pending u64. -/
theorem heapVecU64_grow_push [RlpHeapPlaced] (s0 : State)
    (cursor data value : BitVec 64) (capacity length remaining : Nat)
    (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl11.base + 664#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx25 : s0.readReg64 .x25 = value) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp cursor data capacity length remaining ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧
        heapU64ItemStable ((s0.writeReg64 .x24 data).writeReg64 .x1
          (s0.readReg64 .x23)) sf)
        (heapU64LoopLocals s0.sp cursor data capacity (length + 1) remaining ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ value))) := by
  have hoff : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hguard : (BitVec.ofNat 64 remaining == 0#64) = decide (remaining = 0) := by
    by_cases hz : remaining = 0
    · simp [hz]
    · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
      simp [hz, hnz]
  simp only [Reg.x22, Reg.x25] at hx22 hx25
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
