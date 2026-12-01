module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthChild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 200000
set_option Elab.async false

/-- The pointer/length fields and owned bytes read by the nested length pass.
Descriptor capacity words and all allocation tokens are independent frames. -/
def nestedLengthChildren (record : BitVec 64) : List (List UInt8 × BitVec 64) → SepProp
  | [] => emp
  | (values, data) :: rest =>
    nestedLengthChild record data values ∗ nestedLengthChildren (record + 24#64) rest

/-- The real outer descriptor loop, for any number of arbitrary child lists.
Every descriptor field and byte read is preserved. Cleanup starts only after
all children have contributed their full canonical integer-list encodings. -/
theorem nestedVec_length_loop [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (record : BitVec 64) (acc : Nat)
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hpc : s0.pc = nestedPl18.base + 92#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = record + BitVec.ofNat 64 (24 * children.length))
    (hx9 : s0.readReg64 .x9 = 1#64) (hx10 : s0.readReg64 .x10 = 9#64)
    (hx11 : s0.readReg64 .x11 = record)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedPl18.base + 168#64) s0
      (nestedLengthChildren record children)
      (sepPost (fun sf =>
        sf.readReg64 .x11 = record + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x20 = BitVec.ofNat 64
          (acc + nestedListPayloadLength (children.map Prod.fst)) ∧
        nestedLengthOuterStable s0 sf) (nestedLengthChildren record children)) := by
  induction children generalizing s0 record acc with
  | nil => exact False.elim (hne rfl)
  | cons child rest ih =>
    obtain ⟨values, data⟩ := child
    have hchild := hchildren (values, data) (by simp)
    have hlast : (record + 24#64 == record + BitVec.ofNat 64 (24 * ((values, data) :: rest).length)) =
        decide (rest = []) := by
      by_cases ht : rest = []
      · subst rest; simp
      · have hpos := List.length_pos_iff.mpr ht
        simp only [ht, decide_false]
        simp only [List.length_cons] at hb ⊢
        apply beq_eq_false_iff_ne.mpr
        intro heq
        have hc := (BitVec.add_right_inj record).mp heq
        have hh := congrArg BitVec.toNat hc
        change 24 = (24 * (rest.length + 1)) % 2^64 at hh
        rw [Nat.mod_eq_of_lt hb] at hh
        omega
    have hs := nestedVec_length_child s0 values record data
      (record + BitVec.ofNat 64 (24 * ((values, data) :: rest).length)) acc
      (decide (rest = [])) hchild.1 hchild.2 hlast hpc hrun hx8 hx9 hx10 hx11 hx20
    change SepWP _ _ _ (nestedLengthChild record data values ∗
      nestedLengthChildren (record + 24#64) rest) _
    by_cases ht : rest = []
    · subst rest
      simpa only [List.length_cons, List.length_nil, Nat.mul_zero, Nat.reduceAdd, Nat.mul_one,
        decide_true, decide_false, ↓reduceIte, nestedLengthChildren, sepConj_emp,
        List.map_cons, List.map_nil, nestedListPayloadLength_cons, nestedListPayloadLength_nil,
        Nat.add_zero, encodeVecU8_length, Prod.fst] using hs
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte] at hs
      apply SepWP.seq (SepWP.frame_sepPost hs (F := nestedLengthChildren (record + 24#64) rest))
      intro sm Q hpcm hrunm hm
      rcases hm with ⟨⟨h11m, h20m, hstablem⟩, hQ⟩
      have hbt : 24 * rest.length < 2^64 := by simp only [List.length_cons] at hb; omega
      have htail : ∀ child ∈ rest,
          child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64 :=
        fun child hc => hchildren child (List.mem_cons_of_mem _ hc)
      have hcursor : record + 24#64 + BitVec.ofNat 64 (24 * rest.length) =
          record + BitVec.ofNat 64 (24 * ((values, data) :: rest).length) := by
        simp only [List.length_cons]; bv_arith
      have h8m : sm.readReg64 .x8 = record + 24#64 + BitVec.ofNat 64 (24 * rest.length) := by
        rw [hcursor]
        exact hstablem.2.2.2.2.2.2.1.trans hx8
      have h9m : sm.readReg64 .x9 = 1#64 := by
        exact hstablem.2.2.2.2.2.2.2.1.trans hx9
      have h10m : sm.readReg64 .x10 = 9#64 := by
        exact hstablem.2.2.2.2.2.2.2.2.1.trans hx10
      have hloop := ih sm (record + 24#64) (acc + (encodeVecU8 values).length)
        ht hbt htail hpcm hrunm h8m h9m h10m h11m h20m
      refine SepWP.done_sepPost hloop (F := nestedLengthChild record data values) ?_ ?_ ?_
      · exact Entails.trans hQ (by sep_entail)
      · intro sf _ _ hf
        rcases hf with ⟨h11f, h20f, hstablef⟩
        have hsum : (acc + (encodeVecU8 values).length) + nestedListPayloadLength (rest.map Prod.fst) =
            acc + nestedListPayloadLength (((values, data) :: rest).map Prod.fst) := by
          simp only [List.map_cons, nestedListPayloadLength_cons, encodeVecU8_length]
          omega
        exact ⟨h11f.trans hcursor, by simpa only [hsum] using h20f,
          nestedLengthOuterStable_trans hstablem hstablef⟩
      · change _ ⊢ nestedLengthChild record data values ∗ nestedLengthChildren (record + 24#64) rest
        sep_entail

end CaseStudies.AlloyRlp.Proofs
