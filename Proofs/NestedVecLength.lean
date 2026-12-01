module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthModel
public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 18 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 67 rebase rho sub [0 → 264]

def nestedLengthCharSyms := sym_chars_of% nestedProg18
theorem nestedLengthSyms_eq : nestedLib18.text.symbols = toStringSymbols nestedLengthCharSyms := rfl
theorem nestedLengthSyms_fresh : allFreshCharSymbols nestedLengthCharSyms = true := by decide
gen_placed_fnOffs nestedPC18 nestedLib18 nestedLengthCharSyms nestedLengthSyms_eq nestedLengthSyms_fresh

def nestedLengthInnerStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x8 = s0.readReg64 .x8 ∧
    sf.readReg64 .x9 = s0.readReg64 .x9 ∧ sf.readReg64 .x10 = s0.readReg64 .x10 ∧
    sf.readReg64 .x11 = s0.readReg64 .x11 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    heapU64FinishStable s0 sf

theorem nestedLengthInnerStable_trans {s0 sm sf : State}
    (hm : nestedLengthInnerStable s0 sm) (hf : nestedLengthInnerStable sm sf) :
    nestedLengthInnerStable s0 sf := by
  unfold nestedLengthInnerStable heapU64FinishStable MallocngProcPreserved at *
  simp_all

/-- The signed-byte comparison agrees with the canonical integer threshold. -/
theorem nestedLength_byte_condition (b : BitVec 8) :
    ConditionHolds .GT
      (addsPState32 (BitVec.truncate 32 (b.signExtend 64)) 1#32) =
        decide (b.toNat < 128) := by
  unfold addsPState32
  revert b
  decide

@[simp, arm64_norm, wp_norm] theorem nestedLength_byte_machine (b : UInt8) :
    (if ConditionHolds .GT
        (addsPState32 (BitVec.truncate 32 (b.toBitVec.signExtend 64)) 1#32)
      then 1#64 else 2#64) = BitVec.ofNat 64 (u64Length b.toNat) := by
  rw [nestedLength_byte_condition, u8_integer_length]
  by_cases hs : b.toNat < 128 <;> simp [hs]

/-- One real inner-loop iteration over an arbitrary owned child byte. -/
theorem nestedVec_length_byte [RlpTierCHeapPlaced] (s0 : State)
    (b : UInt8) (bs : List UInt8) (p : BitVec 64) (acc : Nat)
    (hb : (b :: bs).length < 2^64)
    (hpc : s0.pc = nestedPl18.base + 108#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = 1#64)
    (hx12 : s0.readReg64 .x12 = BitVec.ofNat 64 (b :: bs).length)
    (hx13 : s0.readReg64 .x13 = p)
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if bs = [] then 132#64 else 108#64)) s0
      (p ↦₈ b.toBitVec)
      (sepPost (fun sf =>
        sf.readReg64 .x12 = BitVec.ofNat 64 bs.length ∧ sf.readReg64 .x13 = p + 1#64 ∧
        sf.readReg64 .x14 = BitVec.ofNat 64 (acc + u64Length b.toNat) ∧
        nestedLengthInnerStable s0 sf) (p ↦₈ b.toBitVec)) := by
  have hcount : BitVec.ofNat 64 (b :: bs).length - 1#64 =
      BitVec.ofNat 64 bs.length := by simp only [List.length_cons]; bv_arith
  have hadd : BitVec.ofNat 64 (u64Length b.toNat) + BitVec.ofNat 64 acc =
      BitVec.ofNat 64 (acc + u64Length b.toNat) := by bv_arith
  simp only [Reg.x9, Reg.x12, Reg.x13, Reg.x14] at hx9 hx12 hx13 hx14
  unfold nestedLengthInnerStable heapU64FinishStable MallocngProcPreserved
  by_cases ht : bs = []
  · subst bs
    simp only [List.length_nil, List.length_cons, ↓reduceIte] at *
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 bs.length ≠ 0#64 := by
      have hpos : 0 < bs.length := List.length_pos_iff.mpr ht
      simp only [List.length_cons] at hb
      bv_arith
    simp only [ht, ↓reduceIte]
    wp_steps
    wp_done

/-- Any number of arbitrary child bytes, retaining the exact initialized
contents. This is the actual Vec<u8> integer-list length pass. -/
theorem nestedVec_length_bytes [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (p : BitVec 64) (acc : Nat)
    (hne : values ≠ []) (hb : values.length < 2^64)
    (hpc : s0.pc = nestedPl18.base + 108#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = 1#64)
    (hx12 : s0.readReg64 .x12 = BitVec.ofNat 64 values.length)
    (hx13 : s0.readReg64 .x13 = p)
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedPl18.base + 132#64) s0
      (pointsToBytes p (values.map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x12 = 0#64 ∧ sf.readReg64 .x13 = p + BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x14 = BitVec.ofNat 64 (acc + byteListPayloadLength values) ∧
        nestedLengthInnerStable s0 sf) (pointsToBytes p (values.map UInt8.toBitVec))) := by
  induction values generalizing s0 p acc with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
    simp only [List.map_cons, pointsToBytes_cons]
    have hs := nestedVec_length_byte s0 b bs p acc hb hpc hrun hx9 hx12 hx13 hx14
    by_cases ht : bs = []
    · subst bs
      simpa only [List.length_nil, List.length_cons, byteListPayloadLength_cons,
        byteListPayloadLength_nil, Nat.add_zero, List.map_nil, pointsToBytes_nil,
        sepConj_emp, ↓reduceIte] using hs
    · simp only [ht, ↓reduceIte] at hs
      apply SepWP.seq (SepWP.frame_sepPost hs
        (F := pointsToBytes (p + 1#64) (bs.map UInt8.toBitVec)))
      intro sm Q hpcm hrunm hm
      rcases hm with ⟨⟨h12m, h13m, h14m, hstablem⟩, hQ⟩
      have hbt : bs.length < 2^64 := by simp only [List.length_cons] at hb; omega
      have h9m : sm.readReg64 .x9 = 1#64 := hstablem.2.2.2.2.2.2.2.1.trans hx9
      have hloop := ih sm (p + 1#64) (acc + u64Length b.toNat) ht hbt hpcm hrunm
        h9m h12m h13m h14m
      refine SepWP.done_sepPost hloop (F := p ↦₈ b.toBitVec) ?_ ?_ ?_
      · exact Entails.trans hQ (by sep_entail)
      · intro sf _ _ hf
        rcases hf with ⟨h12f, h13f, h14f, hstablef⟩
        have hcursor : p + 1#64 + BitVec.ofNat 64 bs.length =
            p + BitVec.ofNat 64 (b :: bs).length := by simp only [List.length_cons]; bv_arith
        have hsum : (acc + u64Length b.toNat) + byteListPayloadLength bs =
            acc + byteListPayloadLength (b :: bs) := by rw [byteListPayloadLength_cons]; omega
        exact ⟨h12f, h13f.trans hcursor, by simpa only [hsum] using h14f,
          nestedLengthInnerStable_trans hstablem hstablef⟩
      · sep_entail

end CaseStudies.AlloyRlp.Proofs
