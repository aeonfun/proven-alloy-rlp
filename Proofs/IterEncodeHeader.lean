module

public import CaseStudies.AlloyRlp.Proofs.IterEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 Arm64.Obj ProofLib

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem listEncode_header [RlpTierCPlaced] (n cap : Nat) (out : BitVec 64) (s0 : State)
    (hn : n < 2^64) (hcap : cap < 2^64) (hfit : headerLength ⟨true, n⟩ ≤ cap)
    (hpc : s0.pc = tcPl2.base + 168#64) (hrun : s0.status = .Running)
    (hsp_align : s0.spAligned = true)
    (hcl : alloyRlpTierCMultiLib.CodeLoaded tcMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 n)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 cap)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (tcPC2.rebase tcPl2.base (fun _ => none)) (tcPl2.base + 320#64) s0
      (memRegion out (headerLength ⟨true, n⟩) ∗ memRegion (s0.sp + 8#64) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x2 = out + BitVec.ofNat 64 (headerLength ⟨true, n⟩) ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (cap - headerLength ⟨true, n⟩) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ listEncodeStable s0 sf)
        (pointsToBytes out ((encodeHeader ⟨true, n⟩).map UInt8.toBitVec) ∗
          memRegion (s0.sp + 8#64) 8)) := by
  simp only [Reg.x8, Reg.x19, Reg.x2] at hx8 hx19 hx2
  dsimp only [listEncodeStable]
  have hv : (BitVec.ofNat 64 n).toNat = n := by bv_arith
  have hh := headerLength_bounds true (BitVec.ofNat 64 n)
  rw [hv] at hh
  have hnonzero : BitVec.ofNat 64 cap ≠ 0#64 := by bv_arith
  by_cases hs : n < 56
  · have hcmp : (56#64).ule (BitVec.ofNat 64 n) = false := by bv_arith
    rw [headerLength_short true n hs]
    wp_steps
    wp_step
    wp_steps
    simp only [encodeHeader, hs, ↓reduceIte, List.map_cons, List.map_nil,
      pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
    wp_conv_pre => rw [list_short_prefix n hs]
    wp_done
  · have hcmp : (56#64).ule (BitVec.ofNat 64 n) = true := by bv_arith
    have hl : n.log2 < 64 := (Nat.log2_lt (by omega)).2 hn
    let k := 7 - n.log2 / 8
    have hk : k ≤ 7 := by omega
    have hshift : (BitVec.ofNat 64 n).clz >>> 3 = BitVec.ofNat 64 k := by
      simpa only [hv] using clz_bytes (BitVec.ofNat 64 n) (by omega)
    have hlength : headerLength ⟨true, n⟩ = 9 - k := by
      rw [headerLength_long true n (by omega)]
      dsimp only [k]; omega
    have hwidth : n.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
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
    have hsrclen : (unpack64 (rev64 (BitVec.ofNat 64 n))).length = 8 := rfl
    have hdl : ((unpack64 (rev64 (BitVec.ofNat 64 n))).drop k).length = 8 - k := by
      rw [List.length_drop, hsrclen]
    have hsource := pointsToBytes_take_drop (s0.sp + 8#64) k
      (unpack64 (rev64 (BitVec.ofNat 64 n))) (by rw [hsrclen]; omega)
    wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 8#64)
      (rev64 (BitVec.ofNat 64 n)), hsource]
    wp_call listEncode_memcpy_cross
      (out + 1#64, s0.sp + 8#64 + BitVec.ofNat 64 k,
        (unpack64 (rev64 (BitVec.ofNat 64 n))).drop k)
    wp_steps
    apply SepWP.bytes_join (s0.sp + 8#64) (s0.sp + 8#64 + BitVec.ofNat 64 k)
      (unpack64 (rev64 (BitVec.ofNat 64 n)))
      (xs := (unpack64 (rev64 (BitVec.ofNat 64 n))).take k)
      (ys := (unpack64 (rev64 (BitVec.ofNat 64 n))).drop k)
      (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
      (heq := List.take_append_drop k (unpack64 (rev64 (BitVec.ofNat 64 n))))
    apply SepWP.bytes_memRegion (s0.sp + 8#64) 8 (hn := hsrclen)
    wp_conv_pre => simp only [list_long_prefix k hk]
    have hm := encodeHeader_long_bytes true (BitVec.ofNat 64 n) (by omega)
    simp only [hv, hwidth, ↓reduceIte] at hm
    simp only [hm, pointsToBytes_cons, hlength]
    wp_done

end CaseStudies.AlloyRlp.Proofs.Iter
