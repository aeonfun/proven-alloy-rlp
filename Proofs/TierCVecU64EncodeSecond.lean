module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Registers preserved by the encoder's actual second CLZ pass. -/
def wordEncodeSecondStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x8 = s0.readReg64 .x8 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ wordEncodeHighStable s0 sf

theorem wordEncodeSecondStable_trans {s0 sm sf : State}
    (hm : wordEncodeSecondStable s0 sm) (hf : wordEncodeSecondStable sm sf) :
    wordEncodeSecondStable s0 sf := by
  unfold wordEncodeSecondStable wordEncodeHighStable MallocngProcPreserved at *
  simp_all

/-- Successful output malloc initializes the actual RawVec and second pass.
The nonempty branch is derived from the copied word count. -/
theorem pure_tierCVecU64_encode_second_enter [RlpTierCHeapPlaced] (s0 : State)
    (data copy : BitVec 64) (length capacity : Nat)
    (hpos : 0 < length) (hb : length < 2^64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 240#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx20 : s0.readReg64 .x20 = copy) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 length) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 272#64) s0
      (memRegion (s0.sp + 8#64) 32)
      (sepPost (fun sf => sf.readReg64 .x8 = 0#64 ∧ sf.readReg64 .x9 = 0#64 ∧
        sf.readReg64 .x10 = 9#64 ∧ sf.readReg64 .x11 = copy ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x20 = copy ∧ sf.readReg64 .x21 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 length ∧ wordEncodeHighStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ 0#64))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x20, Reg.x21, Reg.x22, Reg.x24] at hx0 hx20 hx21 hx22 hx24
  wp_conv_pre =>
    rw [memRegion_split (s0.sp + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold wordEncodeHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- One real second-pass step, for every word and every canonical width. -/
theorem pure_tierCVecU64_encode_second_step [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (vs : List (BitVec 64)) (p : BitVec 64) (acc : Nat)
    (hb : 8 * (v :: vs).length < 2^64)
    (hpc : s0.pc = nestedPl14.base + 272#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 acc) (hx10 : s0.readReg64 .x10 = 9#64)
    (hx11 : s0.readReg64 .x11 = p)
    (hx23 : s0.readReg64 .x23 = p + BitVec.ofNat 64 (8 * (v :: vs).length)) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none))
      (nestedPl14.base + (if vs = [] then 304#64 else 272#64)) s0 (p ↦₆₄ v)
      (sepPost (fun sf => sf.readReg64 .x9 = BitVec.ofNat 64 (acc + u64Length v.toNat) ∧
        sf.readReg64 .x10 = 9#64 ∧ sf.readReg64 .x11 = p + 8#64 ∧
        wordEncodeSecondStable s0 sf) (p ↦₆₄ v)) := by
  have hadd : BitVec.ofNat 64 (u64Length v.toNat) + BitVec.ofNat 64 acc =
      BitVec.ofNat 64 (acc + u64Length v.toNat) := by bv_arith
  simp only [Reg.x9, Reg.x10, Reg.x11, Reg.x23] at hx9 hx10 hx11 hx23
  unfold wordEncodeSecondStable wordEncodeHighStable MallocngProcPreserved
  by_cases ht : vs = []
  · subst vs
    simp only [List.length_nil, List.length_cons, Nat.mul_one, ↓reduceIte] at *
    wp_steps
    wp_done
  · have hneq : p + 8#64 ≠ p + BitVec.ofNat 64 (8 * (v :: vs).length) := by
      have hp := List.length_pos_iff.mpr ht
      simp only [List.length_cons] at hb ⊢
      bv_arith
    simp only [ht, ↓reduceIte]
    wp_steps
    wp_done

/-- Complete actual second length pass. Its end-pointer comparison uses the
real copied allocation extent, and the input words stay writable and owned. -/
theorem pure_tierCVecU64_encode_second_loop [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (p : BitVec 64) (acc : Nat)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl14.base + 272#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 acc) (hx10 : s0.readReg64 .x10 = 9#64)
    (hx11 : s0.readReg64 .x11 = p)
    (hx23 : s0.readReg64 .x23 = p + BitVec.ofNat 64 (8 * values.length)) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 304#64) s0
      (pointsToBytes p ((u64Slice values).map UInt8.toBitVec))
      (sepPost (fun sf => sf.readReg64 .x9 = BitVec.ofNat 64 (acc + u64PayloadLength values) ∧
        sf.readReg64 .x10 = 9#64 ∧ sf.readReg64 .x11 = p + BitVec.ofNat 64 (8 * values.length) ∧
        wordEncodeSecondStable s0 sf)
        (pointsToBytes p ((u64Slice values).map UInt8.toBitVec))) := by
  induction values generalizing s0 p acc with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    rw [u64Slice_cons_rw]
    have hstep := pure_tierCVecU64_encode_second_step s0 v vs p acc hb hpc hrun hx9 hx10 hx11 hx23
    by_cases ht : vs = []
    · subst vs
      simpa only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.mul_one,
        u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero, u64Slice, List.map_nil,
        List.flatten_nil, pointsToBytes_nil, sepConj_emp, ↓reduceIte] using hstep
    · simp only [ht, ↓reduceIte] at hstep
      apply SepWP.seq (SepWP.frame_sepPost hstep
        (F := pointsToBytes (p + 8#64) ((u64Slice vs).map UInt8.toBitVec)))
      intro sm Q hpcm hrunm hm
      rcases hm with ⟨⟨h9m, h10m, h11m, hstablem⟩, hQ⟩
      have hcursor : p + 8#64 + BitVec.ofNat 64 (8 * vs.length) =
          p + BitVec.ofNat 64 (8 * (v :: vs).length) := by simp only [List.length_cons]; bv_arith
      have hloop := ih sm (p + 8#64) (acc + u64Length v.toNat) ht
        (by simp only [List.length_cons] at hb; omega) hpcm hrunm h9m h10m h11m
        (by rw [hcursor]; exact hstablem.2.2.2.2.2.2.2.2.2.1.trans hx23)
      refine SepWP.done_sepPost hloop (F := p ↦₆₄ v) (Entails.trans hQ (by sep_entail)) ?_ (by sep_entail)
      intro sf _ _ hf
      rcases hf with ⟨h9f, h10f, h11f, hstablef⟩
      have hsum : acc + u64Length v.toNat + u64PayloadLength vs =
          acc + u64PayloadLength (v :: vs) := by rw [u64PayloadLength_cons]; omega
      exact ⟨by simpa only [hsum] using h9f, h10f, h11f.trans hcursor,
        wordEncodeSecondStable_trans hstablem hstablef⟩

end CaseStudies.AlloyRlp.Proofs
