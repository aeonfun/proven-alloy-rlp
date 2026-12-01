module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeAllItems

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The whole real nonempty u64 item-writing loop, for arbitrary words and
all widths. Exact capacity fit excludes every growth branch by arithmetic;
all wide payloads still call the actual stock memcpy. The owned input copy,
RawVec fields, scratch and process/VM metadata are preserved. -/
theorem tierCVecU64_encode_loop [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (p data : BitVec 64) (capacity used : Nat)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hcap : capacity < 2^64) (hfit : used + u64PayloadLength values ≤ capacity)
    (hpc : s0.pc = nestedPl14.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 used)
    (hx23 : s0.readReg64 .x23 = p + BitVec.ofNat 64 (8 * values.length))
    (hx25 : s0.readReg64 .x25 = 128#64) (hx26 : s0.readReg64 .x26 = 8#64)
    (hx27 : s0.readReg64 .x27 = s0.sp + 40#64) (hx28 : s0.readReg64 .x28 = p)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 360#64) s0
      (pointsToBytes p ((u64Slice values).map UInt8.toBitVec) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (s0.sp + 40#64) 8 ∗
        memRegion (data + BitVec.ofNat 64 used) (u64PayloadLength values))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x28 = p + BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (used + u64PayloadLength values) ∧
        wordEncodeItemStable s0 sf)
        (pointsToBytes p ((u64Slice values).map UInt8.toBitVec) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + u64PayloadLength values)) ∗
          memRegion (s0.sp + 40#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((u64Payload values).map UInt8.toBitVec))) := by
  induction values generalizing s0 p used with
  | nil => exact False.elim (hne rfl)
  | cons v vs ih =>
    have hfitv : used + u64Length v.toNat ≤ capacity := by rw [u64PayloadLength_cons] at hfit; omega
    rw [u64Slice_cons_rw]
    by_cases ht : vs = []
    · subst vs
      have hlast : (p + 8#64 == p + BitVec.ofNat 64 (8 * [v].length)) = true := by simp
      have hstep := tierCVecU64_encode_item s0 v p
        (p + BitVec.ofNat 64 (8 * [v].length)) data capacity used true hcap hfitv hlast
        hpc hrun hsp hfp hx22 hx23 hx25 hx26 hx27 hx28 hcl
      simpa only [List.length_nil, List.length_cons, Nat.mul_zero, Nat.mul_one,
        u64PayloadLength_cons, u64PayloadLength_nil, Nat.add_zero, u64Payload_cons, u64Payload_nil,
        List.append_nil, u64Slice, List.map_nil, List.flatten_nil, pointsToBytes_nil,
        sepConj_emp, emp_sepConj, ↓reduceIte] using hstep
    · have hlast : (p + 8#64 == p + BitVec.ofNat 64 (8 * (v :: vs).length)) = false := by
        have hn := List.length_pos_iff.mpr ht
        simp only [List.length_cons] at hb ⊢
        bv_arith
      have hstep := tierCVecU64_encode_item s0 v p
        (p + BitVec.ofNat 64 (8 * (v :: vs).length)) data capacity used false hcap hfitv hlast
        hpc hrun hsp hfp hx22 hx23 hx25 hx26 hx27 hx28 hcl
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 624#64) hcl
      refine SepWP.bind_sepPost hstep
        (F := pointsToBytes (p + 8#64) ((u64Slice vs).map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 (used + u64Length v.toNat)) (u64PayloadLength vs)) ?_ ?_
      · rw [u64PayloadLength_cons,
          memRegion_split (data + BitVec.ofNat 64 used) (u64Length v.toNat) (u64PayloadLength vs)
            (by rw [u64PayloadLength_cons] at hfit; omega)]
        have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (u64Length v.toNat) =
            data + BitVec.ofNat 64 (used + u64Length v.toNat) := by bv_arith
        rw [ha]
        sep_entail
      · intro sm hpcm hrunm hm
        rcases hm with ⟨hvm, h28m, h22m, hstablem⟩
        apply SepWP.done hpcm hrunm
        intro hclm
        have hspm : sm.sp = s0.sp := hstablem.1
        have hcursor : p + 8#64 + BitVec.ofNat 64 (8 * vs.length) =
            p + BitVec.ofNat 64 (8 * (v :: vs).length) := by simp only [List.length_cons]; bv_arith
        have hloop := ih sm (p + 8#64) (used + u64Length v.toNat) ht
          (by simp only [List.length_cons] at hb; omega)
          (by rw [u64PayloadLength_cons] at hfit; omega) hpcm hrunm
          (by simpa only [State.spAligned, hspm] using hsp)
          (by unfold wordEncodeItemStable at hstablem; simp_all)
          h22m (by unfold wordEncodeItemStable at hstablem; simp_all)
          (by unfold wordEncodeItemStable at hstablem; simp_all)
          (by unfold wordEncodeItemStable at hstablem; simp_all)
          (by unfold wordEncodeItemStable at hstablem; simp_all)
          h28m hclm
        refine SepWP.done_sepPost hloop
          (F := (p ↦₆₄ v) ∗
            pointsToBytes (data + BitVec.ofNat 64 used) ((encodeU64 v.toNat).map UInt8.toBitVec)) ?_ ?_ ?_
        · rw [hspm]
          sep_entail
        · intro sf _ _ hf
          rcases hf with ⟨hvf, h28f, h22f, hstablef⟩
          have hsum : used + u64Length v.toNat + u64PayloadLength vs =
              used + u64PayloadLength (v :: vs) := by rw [u64PayloadLength_cons]; omega
          exact ⟨hvm.trans hvf, h28f.trans hcursor, by simpa only [hsum] using h22f,
            wordEncodeItemStable_trans hstablem hstablef⟩
        · rw [hspm, u64PayloadLength_cons, u64Payload_cons, List.map_append,
            pointsToBytes_append, List.length_map]
          have he : (encodeU64 v.toNat).length = u64Length v.toNat := rfl
          rw [he]
          have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (u64Length v.toNat) =
              data + BitVec.ofNat 64 (used + u64Length v.toNat) := by bv_arith
          rw [ha]
          have hs : used + u64Length v.toNat + u64PayloadLength vs =
              used + (u64Length v.toNat + u64PayloadLength vs) := by omega
          rw [hs]
          sep_entail

end CaseStudies.AlloyRlp.Proofs
