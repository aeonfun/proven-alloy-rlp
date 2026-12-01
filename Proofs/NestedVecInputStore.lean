module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual post-memcpy stores write the Rust Vec layout (capacity, data,
length), advance each cursor by its distinct descriptor stride, and branch. -/
theorem nestedInput_child_store [RlpTierCHeapPlaced] (s0 : State)
    (record data cursor : BitVec 64) (length remaining : Nat)
    (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 184#64) (hrun : s0.status = .Running)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = cursor) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      (memRegion record 24)
      (sepPost (fun sf =>
        sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = cursor + 16#64 ∧
        nestedInputLoopStable s0 sf)
        ((record ↦₆₄ BitVec.ofNat 64 length) ∗ ((record + 8#64) ↦₆₄ data) ∗
          ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x23, Reg.x24, Reg.x26, Reg.x27, Reg.x28] at hx23 hx24 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split record 8 16 (by decide), memRegion_split (record + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedInputLoopStable MallocngProcPreserved
  by_cases hl : remaining = 1
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (remaining - 1) ≠ 0#64 := by bv_arith
    simp only [hl, ↓reduceIte]
    wp_steps
    wp_done

/-- Empty children take the real allocation-free branch, write the typed
one-byte dangling pointer, and never load their borrowed payload pointer. -/
theorem nestedInput_child_empty [RlpTierCHeapPlaced] (s0 : State)
    (record input : BitVec 64) (remaining : Nat)
    (hpos : 0 < remaining) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = input + 8#64) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      (pointsTo64RO (input + 8#64) 0#64 ∗ memRegion record 24)
      (sepPost (fun sf =>
        sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = input + 24#64 ∧
        nestedInputLoopStable s0 sf)
        (pointsTo64RO (input + 8#64) 0#64 ∗
          (record ↦₆₄ 0#64) ∗ ((record + 8#64) ↦₆₄ 1#64) ∗ ((record + 16#64) ↦₆₄ 0#64))) := by
  have hdec : BitVec.ofNat 64 remaining - 1#64 = BitVec.ofNat 64 (remaining - 1) := by bv_arith
  simp only [Reg.x26, Reg.x27, Reg.x28] at hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split record 8 16 (by decide), memRegion_split (record + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedInputLoopStable MallocngProcPreserved
  by_cases hl : remaining = 1
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (remaining - 1) ≠ 0#64 := by bv_arith
    simp only [hl, ↓reduceIte]
    wp_steps
    wp_done

/-- The actual helper epilogue writes its owned outer RawVec result and
restores every saved GPR, vector register, frame word, and return address. -/
theorem nestedInput_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity length : Nat)
    (hpc : s0.pc = nestedPl9.base + 232#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 length)
    (hx20 : s0.readReg64 .x20 = out) (hx21 : s0.readReg64 .x21 = data)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedInputSaved s0.sp entry ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp + 96#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 96 ∗ (out ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((out + 8#64) ↦₆₄ data) ∗ ((out + 16#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  simp only [Reg.x19, Reg.x20, Reg.x21, Reg.x22] at hx19 hx20 hx21 hx22
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide), memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedInputSaved
  wp_steps
  rw [memRegion_split s0.sp 8 88 (by decide), memRegion_split (s0.sp + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 64 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
