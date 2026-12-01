module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 200000
set_option Elab.async false

def nestedListPayload (values : List (List UInt8)) : List UInt8 := (values.map encodeVecU8).flatten
@[simp] theorem nestedListPayload_nil : nestedListPayload [] = [] := rfl
@[simp] theorem nestedListPayload_cons (bs : List UInt8) (rest : List (List UInt8)) :
    nestedListPayload (bs :: rest) = encodeVecU8 bs ++ nestedListPayload rest := rfl

theorem nestedListPayload_length (values : List (List UInt8)) :
    (nestedListPayload values).length = nestedListPayloadLength values := by
  simp only [nestedListPayload, List.length_flatten, List.map_map, Function.comp_def,
    nestedListPayloadLength]

/-- The complete real nested item-writing loop for arbitrarily many mixed
empty/nonempty children. All descriptor fields and copied bytes survive;
all canonical child headers/payloads are written with exact VM preservation. -/
theorem nestedVec_encode_loop [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (record data : BitVec 64) (capacity used : Nat)
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hcap : capacity < 2^64)
    (hfit : used + nestedListPayloadLength (children.map Prod.fst) ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = record) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx24 : s0.readReg64 .x24 = record + BitVec.ofNat 64 (24 * children.length))
    (hx26 : s0.readReg64 .x26 = 1#64) (hx27 : s0.readReg64 .x27 = 129#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 1068#64) s0
      (nestedLengthChildren record children ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (s0.sp + 72#64) 8 ∗
        memRegion (data + BitVec.ofNat 64 used) (nestedListPayloadLength (children.map Prod.fst)))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x19 = record + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + nestedListPayloadLength (children.map Prod.fst)) ∧
        nestedEncodeLoopStable s0 sf)
        (nestedLengthChildren record children ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + nestedListPayloadLength (children.map Prod.fst))) ∗
          memRegion (s0.sp + 72#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used)
            ((nestedListPayload (children.map Prod.fst)).map UInt8.toBitVec))) := by
  induction children generalizing s0 record used with
  | nil => exact False.elim (hne rfl)
  | cons child rest ih =>
    obtain ⟨values, p⟩ := child
    have hchild := hchildren (values, p) (by simp)
    have hfitv : used + (encodeVecU8 values).length ≤ capacity := by
      simp only [List.map_cons, nestedListPayloadLength_cons, encodeVecU8_length] at hfit ⊢
      omega
    have hlast : (record + 24#64 == record + BitVec.ofNat 64 (24 * ((values, p) :: rest).length)) =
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
    have hstep := nestedVec_encode_child_step s0 values record p
      (record + BitVec.ofNat 64 (24 * ((values, p) :: rest).length)) data capacity used
      (decide (rest = [])) hchild.1 hchild.2 hcap hfitv hlast hpc hrun hsp hfp hx19 hx21 hx24 hx26 hx27 hcl
    by_cases ht : rest = []
    · subst rest
      simpa only [List.map_cons, List.map_nil, nestedListPayload_cons, nestedListPayload_nil,
        nestedListPayloadLength_cons, nestedListPayloadLength_nil, encodeVecU8_length,
        List.length_cons, List.length_nil, Nat.mul_zero, Nat.reduceAdd, Nat.mul_one,
        Nat.add_zero, List.append_nil, decide_true, ↓reduceIte, nestedLengthChildren, sepConj_emp] using hstep
    · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte] at hstep
      apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 624#64) hcl
      refine SepWP.bind_sepPost hstep
        (F := nestedLengthChildren (record + 24#64) rest ∗
          memRegion (data + BitVec.ofNat 64 (used + (encodeVecU8 values).length))
            (nestedListPayloadLength (rest.map Prod.fst))) ?_ ?_
      · rw [nestedLengthChildren]
        rw [List.map_cons, nestedListPayloadLength_cons, ← encodeVecU8_length,
          memRegion_split (data + BitVec.ofNat 64 used) (encodeVecU8 values).length
            (nestedListPayloadLength (rest.map Prod.fst)) (by rw [encodeVecU8_length]; simp only [List.map_cons, nestedListPayloadLength_cons] at hfit; omega)]
        have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (encodeVecU8 values).length =
            data + BitVec.ofNat 64 (used + (encodeVecU8 values).length) := by bv_arith
        rw [ha]
        sep_entail
      · intro sm hpcm hrunm hm
        rcases hm with ⟨hvm, h19m, h21m, hstablem⟩
        apply SepWP.done hpcm hrunm
        intro hclm
        have hspm : sm.sp = s0.sp := hstablem.1
        have hcursor : record + 24#64 + BitVec.ofNat 64 (24 * rest.length) =
            record + BitVec.ofNat 64 (24 * ((values, p) :: rest).length) := by
          simp only [List.length_cons]; bv_arith
        have hloop := ih sm (record + 24#64) (used + (encodeVecU8 values).length) ht
          (by simp only [List.length_cons] at hb; omega)
          (fun child hc => hchildren child (List.mem_cons_of_mem _ hc))
          (by simp only [List.map_cons, nestedListPayloadLength_cons, encodeVecU8_length] at hfit ⊢; omega)
          hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
          (by rw [hstablem.2.1, hfp, hspm]) h19m h21m
          ((hstablem.2.2.2.1.trans hx24).trans hcursor.symm)
          (hstablem.2.2.2.2.1.trans hx26)
          (hstablem.2.2.2.2.2.1.trans hx27) hclm
        refine SepWP.done_sepPost hloop
          (F := nestedLengthChild record p values ∗
            pointsToBytes (data + BitVec.ofNat 64 used) ((encodeVecU8 values).map UInt8.toBitVec)) ?_ ?_ ?_
        · rw [hspm]
          sep_entail
        · intro sf _ _ hf
          rcases hf with ⟨hvf, h19f, h21f, hstablef⟩
          have hsum : used + (encodeVecU8 values).length + nestedListPayloadLength (rest.map Prod.fst) =
              used + nestedListPayloadLength (((values, p) :: rest).map Prod.fst) := by
            simp only [List.map_cons, nestedListPayloadLength_cons, encodeVecU8_length]; omega
          exact ⟨hvm.trans hvf, h19f.trans hcursor, by simpa only [hsum] using h21f,
            nestedEncodeLoopStable_trans hstablem hstablef⟩
        · rw [hspm, List.map_cons, nestedListPayload_cons, List.map_append,
            pointsToBytes_append, List.length_map, nestedLengthChildren]
          have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (encodeVecU8 values).length =
              data + BitVec.ofNat 64 (used + (encodeVecU8 values).length) := by bv_arith
          rw [ha, nestedListPayloadLength_cons, ← encodeVecU8_length]
          have hs : used + (encodeVecU8 values).length + nestedListPayloadLength (rest.map Prod.fst) =
              used + ((encodeVecU8 values).length + nestedListPayloadLength (rest.map Prod.fst)) := by omega
          rw [hs]
          sep_entail

end CaseStudies.AlloyRlp.Proofs
