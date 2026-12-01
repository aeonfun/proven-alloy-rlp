module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeByte

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical integer-list payload of an arbitrary byte vector. -/
def byteListPayload (values : List UInt8) : List UInt8 :=
  (values.map fun b => encodeUInt b.toNat).flatten

@[simp] theorem byteListPayload_nil : byteListPayload [] = [] := rfl
@[simp] theorem byteListPayload_cons (b : UInt8) (bs : List UInt8) :
    byteListPayload (b :: bs) = encodeUInt b.toNat ++ byteListPayload bs := rfl

theorem byteListPayload_length (values : List UInt8) :
    (byteListPayload values).length = byteListPayloadLength values := by
  induction values with
  | nil => rfl
  | cons b bs ih =>
    simp only [byteListPayload_cons, List.length_append, ih, byteListPayloadLength_cons]
    rfl

/-- Complete actual integer-encoding payload loop for any nonempty byte
vector. Every input byte is preserved, every output byte is canonical, and
exact capacity fit excludes all real growth/reserve branches. -/
theorem pure_nestedVec_encode_bytes [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (p data : BitVec 64) (capacity used : Nat)
    (hne : values ≠ []) (hb : values.length < 2^64) (hcap : capacity < 2^64)
    (hfit : used + byteListPayloadLength values ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 912#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = p) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx27 : s0.readReg64 .x27 = 129#64)
    (hx28 : s0.readReg64 .x28 = BitVec.ofNat 64 values.length) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 612#64) s0
      (pointsToBytes p (values.map UInt8.toBitVec) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        memRegion (data + BitVec.ofNat 64 used) (byteListPayloadLength values))
      (sepPost (fun sf => sf.readReg64 .x20 = p + BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x28 = 0#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + byteListPayloadLength values) ∧
        nestedEncodeByteStable s0 sf)
        (pointsToBytes p (values.map UInt8.toBitVec) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + byteListPayloadLength values)) ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((byteListPayload values).map UInt8.toBitVec))) := by
  induction values generalizing s0 p used with
  | nil => exact False.elim (hne rfl)
  | cons b bs ih =>
    have hfitb : used + u64Length b.toNat ≤ capacity := by rw [byteListPayloadLength_cons] at hfit; omega
    have hstep := pure_nestedVec_encode_byte s0 b bs p data capacity used hb hcap hfitb
      hpc hrun hsp hfp hx20 hx21 hx27 hx28
    by_cases ht : bs = []
    · subst bs
      simpa only [List.map_cons, List.map_nil, pointsToBytes_cons, pointsToBytes_nil,
        List.length_cons, List.length_nil, byteListPayloadLength_cons, byteListPayloadLength_nil,
        byteListPayload_cons, byteListPayload_nil, List.append_nil, Nat.add_zero, Nat.reduceAdd,
        sepConj_emp, emp_sepConj, ↓reduceIte] using hstep
    · simp only [ht, ↓reduceIte] at hstep
      refine SepWP.bind_sepPost hstep
        (F := pointsToBytes (p + 1#64) (bs.map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 (used + u64Length b.toNat)) (byteListPayloadLength bs)) ?_ ?_
      · rw [List.map_cons, pointsToBytes_cons, byteListPayloadLength_cons,
          memRegion_split (data + BitVec.ofNat 64 used) (u64Length b.toNat) (byteListPayloadLength bs)
            (by rw [byteListPayloadLength_cons] at hfit; omega)]
        have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (u64Length b.toNat) =
            data + BitVec.ofNat 64 (used + u64Length b.toNat) := by bv_arith
        rw [ha]
        sep_entail
      · intro sm hpcm hrunm hm
        rcases hm with ⟨h20m, h28m, h21m, hstablem⟩
        have hspm : sm.sp = s0.sp := hstablem.1
        have hloop := ih sm (p + 1#64) (used + u64Length b.toNat) ht
          (by simp only [List.length_cons] at hb; omega) (by rw [byteListPayloadLength_cons] at hfit; omega)
          hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
          (by unfold nestedEncodeByteStable at hstablem; simp_all) h20m h21m
          (by unfold nestedEncodeByteStable at hstablem; simp_all) h28m
        refine SepWP.done_sepPost hloop
          (F := (p ↦₈ b.toBitVec) ∗
            pointsToBytes (data + BitVec.ofNat 64 used) ((encodeUInt b.toNat).map UInt8.toBitVec)) ?_ ?_ ?_
        · rw [hspm]
          sep_entail
        · intro sf _ _ hf
          rcases hf with ⟨h20f, h28f, h21f, hstablef⟩
          have hcursor : p + 1#64 + BitVec.ofNat 64 bs.length =
              p + BitVec.ofNat 64 (b :: bs).length := by simp only [List.length_cons]; bv_arith
          have hsum : used + u64Length b.toNat + byteListPayloadLength bs =
              used + byteListPayloadLength (b :: bs) := by rw [byteListPayloadLength_cons]; omega
          exact ⟨h20f.trans hcursor, h28f, by simpa only [hsum] using h21f,
            nestedEncodeByteStable_trans hstablem hstablef⟩
        · rw [hspm, List.map_cons, pointsToBytes_cons, byteListPayload_cons, List.map_append,
            pointsToBytes_append, List.length_map]
          have he : (encodeUInt b.toNat).length = u64Length b.toNat := rfl
          rw [he, byteListPayloadLength_cons]
          have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (u64Length b.toNat) =
              data + BitVec.ofNat 64 (used + u64Length b.toNat) := by bv_arith
          rw [ha]
          have hs : used + u64Length b.toNat + byteListPayloadLength bs =
              used + (u64Length b.toNat + byteListPayloadLength bs) := by omega
          rw [hs]
          sep_entail

end CaseStudies.AlloyRlp.Proofs
