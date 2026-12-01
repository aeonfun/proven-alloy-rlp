module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeSecondLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The canonical integer encoding of one byte, including zero and the
signed-byte branch used by the actual nested encoder. -/
theorem encodeUInt_byte (b : UInt8) :
    encodeUInt b.toNat = if b = 0 then [128] else
      if b.toNat < 128 then [b] else [129, b] := by
  cases b
  rename_i bv
  revert bv
  decide

def nestedEncodeByteStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem nestedEncodeByteStable_trans {s0 sm sf : State}
    (hm : nestedEncodeByteStable s0 sm) (hf : nestedEncodeByteStable sm sf) :
    nestedEncodeByteStable s0 sf := by
  unfold nestedEncodeByteStable MallocngProcPreserved at *
  simp_all

/-- Every actual byte-encoding branch: zero, positive signed byte and
negative signed byte. Exact fit excludes each real grow/reserve call. -/
theorem pure_nestedVec_encode_byte [RlpTierCHeapPlaced] (s0 : State)
    (b : UInt8) (bs : List UInt8) (p data : BitVec 64) (capacity used : Nat)
    (hb : (b :: bs).length < 2^64) (hcap : capacity < 2^64)
    (hfit : used + u64Length b.toNat ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 912#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = p) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx27 : s0.readReg64 .x27 = 129#64)
    (hx28 : s0.readReg64 .x28 = BitVec.ofNat 64 (b :: bs).length) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if bs = [] then 612#64 else 912#64)) s0
      ((p ↦₈ b.toBitVec) ∗ ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 56#64) ↦₆₄ data) ∗ ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        memRegion (data + BitVec.ofNat 64 used) (u64Length b.toNat))
      (sepPost (fun sf => sf.readReg64 .x20 = p + 1#64 ∧
        sf.readReg64 .x28 = BitVec.ofNat 64 bs.length ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + u64Length b.toNat) ∧
        nestedEncodeByteStable s0 sf)
        ((p ↦₈ b.toBitVec) ∗ ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + u64Length b.toNat)) ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeUInt b.toNat).map UInt8.toBitVec))) := by
  have hcount : BitVec.ofNat 64 (b :: bs).length - 1#64 = BitVec.ofNat 64 bs.length := by
    simp only [List.length_cons]; bv_arith
  have hlast : (BitVec.ofNat 64 (b :: bs).length == 1#64) = decide (bs = []) := by
    by_cases ht : bs = []
    · subst bs; rfl
    · have hl := List.length_pos_iff.mpr ht
      simp only [ht, decide_false, List.length_cons]
      simp only [List.length_cons] at hb
      bv_arith
  simp only [Reg.fp, Reg.x20, Reg.x21, Reg.x27, Reg.x28] at hfp hx20 hx21 hx27 hx28
  unfold nestedEncodeByteStable MallocngProcPreserved
  by_cases hz : b = 0
  · subst b
    simp only [show (0 : UInt8).toNat = 0 from rfl, show u64Length 0 = 1 from rfl,
      show encodeUInt 0 = [128] from rfl, List.map_cons, List.map_nil] at hfit ⊢
    have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
    have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
    wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim
    intro old
    cases ht : bs <;> simp only [ht, List.cons_ne_nil, ↓reduceIte, decide_true, decide_false] at hlast ⊢
    all_goals wp_steps; wp_done
  · by_cases hs : b.toNat < 128
    · have hnz : BitVec.signExtend 32 b.toBitVec ≠ 0#32 := by
        have h : b.toBitVec ≠ 0#8 := by intro he; exact hz (UInt8.eq_of_toBitVec_eq he)
        bv_bits
      have hsign : (BitVec.signExtend 32 b.toBitVec).getLsbD 31 = false := by
        have ht : b.toBitVec.toNat < 128 := hs
        bv_bits
      have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by
        rw [u8_integer_length, ite_eq_left hs] at hfit; bv_arith
      have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
      simp only [encodeUInt_byte, hz, ↓reduceIte, hs, u8_integer_length, List.map_cons, List.map_nil]
      wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
      apply SepWP.exists_elim
      intro old
      cases ht : bs <;> simp only [ht, List.cons_ne_nil, ↓reduceIte, decide_true, decide_false] at hlast ⊢
      all_goals wp_steps; wp_done
    · have hnz : BitVec.signExtend 32 b.toBitVec ≠ 0#32 := by
        have hb : 128 ≤ b.toBitVec.toNat := by exact Nat.le_of_not_gt hs
        bv_bits
      have hsign : (BitVec.signExtend 32 b.toBitVec).getLsbD 31 = true := by
        have hb : 128 ≤ b.toBitVec.toNat := by exact Nat.le_of_not_gt hs
        bv_bits
      have hfit2 : used + 2 ≤ capacity := by simpa only [u8_integer_length, hs, ↓reduceIte] using hfit
      have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
      have hnotfull2 : BitVec.ofNat 64 capacity ≠ BitVec.ofNat 64 used + 1#64 := by bv_arith
      have hadd : BitVec.ofNat 64 used + 1#64 + 1#64 = BitVec.ofNat 64 (used + 2) := by bv_arith
      simp only [encodeUInt_byte, hz, hs, ↓reduceIte, u8_integer_length, List.map_cons, List.map_nil]
      wp_conv_pre => rw [memRegion_split (data + BitVec.ofNat 64 used) 1 1 (by decide)]
      wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
      repeat' (apply SepWP.exists_elim; intro)
      cases ht : bs <;> simp only [ht, List.cons_ne_nil, ↓reduceIte, decide_true, decide_false] at hlast ⊢
      all_goals wp_steps; wp_done

end CaseStudies.AlloyRlp.Proofs
