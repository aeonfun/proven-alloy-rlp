module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeSize

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One real inner-loop iteration over an arbitrary owned child byte. -/
theorem pure_nestedVec_encode_second_byte [RlpTierCHeapPlaced] (s0 : State)
    (b : UInt8) (bs : List UInt8) (p : BitVec 64) (acc : Nat)
    (hb : (b :: bs).length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 352#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = 1#64)
    (hx12 : s0.readReg64 .x12 = BitVec.ofNat 64 (b :: bs).length)
    (hx13 : s0.readReg64 .x13 = p)
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 acc) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if bs = [] then 376#64 else 352#64)) s0
      (p ↦₈ b.toBitVec)
      (sepPost (fun sf =>
        sf.readReg64 .x12 = BitVec.ofNat 64 bs.length ∧ sf.readReg64 .x13 = p + 1#64 ∧
        sf.readReg64 .x14 = BitVec.ofNat 64 (acc + u64Length b.toNat) ∧
        nestedEncodeLengthInnerStable s0 sf) (p ↦₈ b.toBitVec)) := by
  have hcount : BitVec.ofNat 64 (b :: bs).length - 1#64 =
      BitVec.ofNat 64 bs.length := by simp only [List.length_cons]; bv_arith
  have hadd : BitVec.ofNat 64 (u64Length b.toNat) + BitVec.ofNat 64 acc =
      BitVec.ofNat 64 (acc + u64Length b.toNat) := by bv_arith
  simp only [Reg.x9, Reg.x12, Reg.x13, Reg.x14] at hx9 hx12 hx13 hx14
  unfold nestedEncodeLengthInnerStable heapU64FinishStable MallocngProcPreserved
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
theorem pure_nestedVec_encode_second_bytes [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (p : BitVec 64) (acc : Nat)
    (hne : values ≠ []) (hb : values.length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 352#64) (hrun : s0.status = .Running)
    (hx9 : s0.readReg64 .x9 = 1#64)
    (hx12 : s0.readReg64 .x12 = BitVec.ofNat 64 values.length)
    (hx13 : s0.readReg64 .x13 = p)
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 acc) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 376#64) s0
      (pointsToBytes p (values.map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x12 = 0#64 ∧ sf.readReg64 .x13 = p + BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x14 = BitVec.ofNat 64 (acc + byteListPayloadLength values) ∧
        nestedEncodeLengthInnerStable s0 sf) (pointsToBytes p (values.map UInt8.toBitVec))) := by
  induction values generalizing s0 p acc with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
    simp only [List.map_cons, pointsToBytes_cons]
    have hs := pure_nestedVec_encode_second_byte s0 b bs p acc hb hpc hrun hx9 hx12 hx13 hx14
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
          nestedEncodeLengthInnerStable_trans hstablem hstablef⟩
      · sep_entail

end CaseStudies.AlloyRlp.Proofs
