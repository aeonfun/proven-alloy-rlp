module

public import CaseStudies.AlloyRlp.Proofs.IterEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem listEncode_item [RlpTierCPlaced] (v : BitVec 64) (remaining cap : Nat)
    (p out : BitVec 64) (s0 : State)
    (hrem : 8 * (remaining + 1) < 2^64)
    (hcap : cap < 2^64) (hfit : u64Length v.toNat ≤ cap)
    (hpc : s0.pc = tcPl2.base + 320#64) (hrun : s0.status = .Running)
    (hsp_align : s0.spAligned = true)
    (hcl : alloyRlpTierCMultiLib.CodeLoaded tcMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = p)
    (hx2 : s0.readReg64 .x2 = out)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 cap)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 (8 * (remaining + 1))) :
    SepWP (tcPC2.rebase tcPl2.base (fun _ => none))
      (tcPl2.base + (if remaining = 0 then 472#64 else 320#64)) s0
      (pointsTo64RO p v ∗ memRegion out (u64Length v.toNat) ∗ memRegion (s0.sp + 8#64) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x2 = out + BitVec.ofNat 64 (u64Length v.toNat) ∧
        sf.readReg64 .x20 = p + 8#64 ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (cap - u64Length v.toNat) ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 (8 * remaining) ∧ listEncodeStable s0 sf)
        (pointsTo64RO p v ∗ pointsToBytes out ((encodeU64 v.toNat).map UInt8.toBitVec) ∗
          memRegion (s0.sp + 8#64) 8)) := by
  by_cases hremaining : remaining = 0
  all_goals
    simp only [hremaining, ↓reduceIte]
    simp only [Reg.x20, Reg.x2, Reg.x24, Reg.x23] at hx20 hx2 hx24 hx23
    dsimp only [listEncodeStable]
    have hb := u64Length_bounds v
    have hcount : BitVec.ofNat 64 (8 * (remaining + 1)) - 8#64 =
        BitVec.ofNat 64 (8 * remaining) := by bv_arith
    have hguard : (BitVec.ofNat 64 (8 * (remaining + 1)) != 8#64) = decide (remaining ≠ 0) := by
      by_cases hr : remaining = 0 <;> simp [hr] <;> bv_arith
    try simp only [ne_eq, hremaining, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false] at hguard
    have hnonzero : BitVec.ofNat 64 cap ≠ 0#64 := by bv_arith
    by_cases hz : v = 0#64
    · subst v
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, u64Length_short 0 (by decide)]
      rw [encodeU64_short 0 (by decide)]
      simp only [↓reduceIte, List.map_cons, List.map_nil]
      wp_steps
      wp_step
      wp_steps
      wp_done
    · by_cases hs : v.toNat < 128
      · have hval : v.toNat ≠ 0 := by bv_arith
        have hcmp : (128#64).ule v = false := by bv_arith
        simp only [u64Length_short _ hs, encodeU64_short _ hs, hval,
          ↓reduceIte, List.map_cons, List.map_nil]
        wp_steps
        wp_step
        wp_steps
        wp_done
      · have hl : v.toNat.log2 < 64 := (Nat.log2_lt (by omega)).2 v.isLt
        have hcmp : (128#64).ule v = true := by bv_arith
        let k := 7 - v.toNat.log2 / 8
        have hk : k ≤ 7 := by omega
        have hshift : v.clz >>> 3 = BitVec.ofNat 64 k := clz_bytes v (by omega)
        have hlength : u64Length v.toNat = 9 - k := by
          rw [u64Length_long v (by omega)]
          dsimp only [k]; omega
        have hwidth : v.toNat.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
        have hsafe : (BitVec.ofNat 64 (8 - k)).ule (BitVec.ofNat 64 cap - 1#64) = true := by
          rw [hlength] at hfit
          bv_arith
        wp_conv_pre => rw [hlength, memRegion_split' (n := 1) (k := 8 - k)
          (by omega) rfl (by omega)]
        wp_cut_codeLoaded
        wp_steps
        repeat' (wp_step; wp_steps)
        apply SepWP.done
        · wp_norm_lhs
        · wp_norm_lhs
        intro hcl_m
        have hsrclen : (unpack64 (rev64 v)).length = 8 := rfl
        have hdl : ((unpack64 (rev64 v)).drop k).length = 8 - k := by rw [List.length_drop, hsrclen]
        have hsource := pointsToBytes_take_drop (s0.sp + 8#64) k (unpack64 (rev64 v))
          (by rw [hsrclen]; omega)
        wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 8#64) (rev64 v), hsource]
        wp_call listEncode_memcpy_cross
          (out + 1#64, s0.sp + 8#64 + BitVec.ofNat 64 k, (unpack64 (rev64 v)).drop k)
        wp_steps
        apply SepWP.bytes_join (s0.sp + 8#64) (s0.sp + 8#64 + BitVec.ofNat 64 k)
          (unpack64 (rev64 v))
          (xs := (unpack64 (rev64 v)).take k) (ys := (unpack64 (rev64 v)).drop k)
          (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
          (heq := List.take_append_drop k (unpack64 (rev64 v)))
        apply SepWP.bytes_memRegion (s0.sp + 8#64) 8 (hn := hsrclen)
        wp_conv_pre => simp only [u64_encode_prefix k hk]
        simp only [encodeU64_long_bytes v (by omega), hwidth, pointsToBytes_cons, hlength]
        wp_done

end CaseStudies.AlloyRlp.Proofs.Iter
