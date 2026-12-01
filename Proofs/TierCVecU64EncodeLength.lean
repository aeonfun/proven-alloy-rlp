module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Encode

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers outside the actual encoder's first CLZ length pass. -/
def wordEncodeLengthStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    wordEncodeHighStable s0 sf

theorem wordEncodeLengthStable_trans {s0 sm sf : State}
    (hm : wordEncodeLengthStable s0 sm) (hf : wordEncodeLengthStable sm sf) :
    wordEncodeLengthStable s0 sf := by
  unfold wordEncodeLengthStable wordEncodeHighStable MallocngProcPreserved at *
  simp_all

/-- First real length pass over every u64 value, with exact writable copy
ownership. The output allocation size is computed before encoding starts. -/
theorem tierCVecU64_encode_length_step [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (vs : List (BitVec 64)) (p : BitVec 64) (acc : Nat)
    (hb : 8 * (v :: vs).length < 2^64)
    (hpc : s0.pc = nestedPl14.base + 136#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = 9#64) (hx10 : s0.readReg64 .x10 = p)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * (v :: vs).length))
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none))
      (nestedPl14.base + (if vs = [] then 168#64 else 136#64)) s0
      (p ↦₆₄ v)
      (sepPost (fun sf =>
        sf.readReg64 .x9 = 9#64 ∧ sf.readReg64 .x10 = p + 8#64 ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 * vs.length) ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (acc + u64Length v.toNat) ∧
        wordEncodeLengthStable s0 sf) (p ↦₆₄ v)) := by
  have hcount : BitVec.ofNat 64 (8 * (v :: vs).length) - 8#64 =
      BitVec.ofNat 64 (8 * vs.length) := by simp only [List.length_cons]; bv_arith
  have hadd : BitVec.ofNat 64 (u64Length v.toNat) + BitVec.ofNat 64 acc =
      BitVec.ofNat 64 (acc + u64Length v.toNat) := by bv_arith
  simp only [Reg.x9, Reg.x10, Reg.x22, Reg.x8] at hx9 hx10 hx22 hx8
  unfold wordEncodeLengthStable wordEncodeHighStable MallocngProcPreserved
  by_cases ht : vs = []
  · subst vs
    simp only [List.length_nil, List.length_cons, ↓reduceIte, Nat.mul_zero] at *
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 (8 * vs.length) ≠ 0#64 := by
      have hpos : 0 < vs.length := List.length_pos_iff.mpr ht
      simp only [List.length_cons] at hb
      bv_arith
    simp only [ht, ↓reduceIte]
    wp_steps
    wp_done

theorem tierCVecU64_encode_length_loop [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (p : BitVec 64) (acc : Nat)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl14.base + 136#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = 9#64) (hx10 : s0.readReg64 .x10 = p)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length))
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 168#64) s0
      (pointsToBytes p ((u64Slice values).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x9 = 9#64 ∧ sf.readReg64 .x10 = p + BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x22 = 0#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (acc + u64PayloadLength values) ∧
        wordEncodeLengthStable s0 sf)
        (pointsToBytes p ((u64Slice values).map UInt8.toBitVec))) := by
  induction values generalizing s0 p acc with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    rw [u64Slice_cons_rw]
    have hstep := tierCVecU64_encode_length_step s0 v vs p acc hb hpc hrun hx9 hx10 hx22 hx8
    by_cases ht : vs = []
    · subst vs
      simpa only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.mul_one,
        u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero,
        u64Slice, List.map_nil, List.flatten_nil, pointsToBytes_nil, sepConj_emp,
        Nat.reduceAdd, Nat.reduceMul, ↓reduceIte] using hstep
    · simp only [ht, ↓reduceIte] at hstep
      apply SepWP.seq (SepWP.frame_sepPost hstep
        (F := pointsToBytes (p + 8#64) ((u64Slice vs).map UInt8.toBitVec)))
      intro sm Q hpcm hrunm hm
      rcases hm with ⟨⟨h9m, h10m, h22m, h8m, hstablem⟩, hQ⟩
      have hbt : 8 * vs.length < 2^64 := by simp only [List.length_cons] at hb; omega
      have hloop := ih sm (p + 8#64) (acc + u64Length v.toNat) ht hbt hpcm hrunm
        h9m h10m h22m h8m
      refine SepWP.done_sepPost hloop (F := p ↦₆₄ v) ?_ ?_ ?_
      · exact Entails.trans hQ (by sep_entail)
      · intro sf _ _ hf
        rcases hf with ⟨h9f, h10f, h22f, h8f, hstablef⟩
        have hcursor : p + 8#64 + BitVec.ofNat 64 (8 * vs.length) =
            p + BitVec.ofNat 64 (8 * (v :: vs).length) := by
          simp only [List.length_cons]; bv_arith
        have hsum : (acc + u64Length v.toNat) + u64PayloadLength vs =
            acc + u64PayloadLength (v :: vs) := by rw [u64PayloadLength_cons]; omega
        exact ⟨h9f, h10f.trans hcursor, h22f, by simpa only [hsum] using h8f,
          wordEncodeLengthStable_trans hstablem hstablef⟩
      · sep_entail

end CaseStudies.AlloyRlp.Proofs
