module

public import CaseStudies.AlloyRlp.Proofs.TierCMemcpy
public import CaseStudies.AlloyRlp.Proofs.U64EncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tc 3 alloyRlpTierCMultiLib RlpTierCPlaced 50 rebase rho sub [0 → 196]
def nonZeroEncodeCharSyms := sym_chars_of% tcProg3
theorem nonZeroEncodeSyms_eq : tcLib3.text.symbols = toStringSymbols nonZeroEncodeCharSyms := rfl
theorem nonZeroEncodeSyms_fresh : allFreshCharSymbols nonZeroEncodeCharSyms = true := by decide
gen_placed_fnOffs tcPC3 tcLib3 nonZeroEncodeCharSyms nonZeroEncodeSyms_eq nonZeroEncodeSyms_fresh

theorem nonZeroEncode_memcpy_cross [RlpTierCPlaced] :
    subroutine_ok (tcPC3.rebase tcPl3.base (fun _ => none)) (tcMpl.base 12)
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpySpec) :=
  tc_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem nonZeroEncode_memcpy_address [RlpTierCPlaced] :
    tcPl3.ρ "memcpy" = tcMpl.base 12 := by
  have h : lookupBlockSym "memcpy" alloyRlpTierCMultiLib.blocks = some (12, 0) := by decide
  simp [tcPl3, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem nonZeroEncode_placed [RlpTierCPlaced] (value : BitVec 64) (initial : List UInt8) :
    let prog := tcPC3.rebase tcPl3.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_nonzero_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl
          (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
          [] initial (fun _ => encodeNonZeroU64Into value.toNat initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, value), (.x1, a.output), (.x2, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hx2 := hargs (.x2, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  by_cases hz : value.toNat = 0
  · simp only [encodeNonZeroU64Into, hz, ↓reduceIte, tierCFailure]
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 4096 4064 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  · simp only [encodeNonZeroU64Into, hz, ↓reduceIte]
    by_cases hs : value.toNat < 128
    · have hlength : (encodeU64 value.toNat).length = 1 := u64Length_short _ hs
      cases initial with
      | nil =>
        simp only [List.length_nil] at hx2
        simp [encodeInto, hlength]
        wp_steps
        repeat' (wp_step; wp_steps)
        rw [memRegion_split_sub a.sp 4096 4064 32,
          memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
          memRegion_split_sub a.sp 16 8 8]
        wp_done
      | cons b tail =>
        simp only [List.length_cons] at hb hx2
        simp only [encodeInto, hlength, List.length_cons, Nat.succ_le_succ_iff,
          Nat.zero_le, ↓reduceIte]
        rw [encodeU64_short _ hs]
        simp only [hz, ↓reduceIte, List.map_cons, List.map_nil, List.drop_succ_cons,
          List.drop_zero, List.nil_append, List.cons_append, pointsToBytes_cons,
          encode_byte_ofNat]
        wp_steps
        repeat' (wp_step; wp_steps)
        rw [memRegion_split_sub a.sp 4096 4064 32,
          memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
          memRegion_split_sub a.sp 16 8 8]
        wp_done
    · have hl : value.toNat.log2 < 64 := (Nat.log2_lt hz).2 value.isLt
      let k := 7 - value.toNat.log2 / 8
      have hk : k ≤ 7 := by omega
      have hshift : value.clz >>> 3 = BitVec.ofNat 64 k := clz_bytes value hz
      have hlength : (encodeU64 value.toNat).length = 9 - k := by
        change u64Length _ = _
        rw [u64Length_long value (by omega)]
        dsimp only [k]; omega
      have hwidth : value.toNat.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
      by_cases hfit : 9 - k ≤ initial.length
      · have hsplit := pointsToBytes_take_drop a.output (9 - k) (initial.map UInt8.toBitVec)
          (by simpa only [List.length_map] using hfit)
        have htake : ((initial.map UInt8.toBitVec).take (9 - k)).length = 9 - k := by
          simp only [List.length_take, List.length_map]; omega
        have hforget : pointsToBytes a.output ((initial.map UInt8.toBitVec).take (9 - k)) ⊢
            memRegion a.output (9 - k) := by
          simpa only [htake] using pointsToBytes_entails_memRegion a.output
            ((initial.map UInt8.toBitVec).take (9 - k))
        wp_conv_pre => rw [hsplit]; simp only [sepConj_assoc]
        refine SepWP.weaken_pre (P' :=
          memRegion a.output (9 - k) ∗
            pointsToBytes (a.output + BitVec.ofNat 64 (9 - k))
              ((initial.map UInt8.toBitVec).drop (9 - k)) ∗
            memRegion (a.sp - 4096#64) 4096 ∗ alloyRlpTierCMultiLib.dataInit tcMpl)
          (sepConj_mono_left hforget) ?_
        wp_conv_pre => rw [memRegion_split' (n := 1) (k := 8 - k) (by omega) rfl (by omega)]
        wp_cut_codeLoaded
        wp_steps
        repeat' (wp_step; wp_steps)
        have hcall : tcPl3.base + 164#64 +
            (tcMpl.base 12 - tcPl3.base - 164#64) = tcMpl.base 12 := by bv_lin
        simp only [hcall]
        apply SepWP.done
        · wp_norm_lhs
        · wp_norm_lhs
        intro hcl_m
        have hsrclen : (unpack64 (rev64 value)).length = 8 := rfl
        have hdl : ((unpack64 (rev64 value)).drop k).length = 8 - k := by
          rw [List.length_drop, hsrclen]
        have hsource := pointsToBytes_take_drop (a.sp - 56#64) k (unpack64 (rev64 value))
          (by rw [hsrclen]; omega)
        wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (a.sp - 56#64) (rev64 value), hsource]
        wp_call nonZeroEncode_memcpy_cross
          (a.output + 1#64, a.sp - 56#64 + BitVec.ofNat 64 k, (unpack64 (rev64 value)).drop k)
        wp_steps
        repeat' (wp_step; wp_steps)
        apply SepWP.bytes_join (a.sp - 56#64) (a.sp - 56#64 + BitVec.ofNat 64 k)
          (unpack64 (rev64 value))
          (xs := (unpack64 (rev64 value)).take k) (ys := (unpack64 (rev64 value)).drop k)
          (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
          (heq := List.take_append_drop k (unpack64 (rev64 value)))
        apply SepWP.bytes_memRegion (a.sp - 56#64) 8 (hn := hsrclen)
        wp_conv_pre => simp only [u64_encode_prefix k hk]
        simp only [encodeInto, hlength, hfit, ↓reduceIte, List.map_append,
          encodeU64_long_bytes value (by omega), hwidth, ← List.map_drop]
        simp [k, pointsToBytes_cons, pointsToBytes_append,
          List.length_drop, hsrclen, BitVec.ofNat_add]
        rw [memRegion_split_sub a.sp 4096 4040 56,
          memRegion_split_sub a.sp 56 8 48, memRegion_split_sub a.sp 48 16 32,
          memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
          memRegion_split_sub a.sp 16 8 8]
        wp_done
      · simp only [encodeInto, hlength, hfit, ↓reduceIte]
        wp_steps
        repeat' (wp_step; wp_steps)
        rw [memRegion_split_sub a.sp 4096 4064 32,
          memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
          memRegion_split_sub a.sp 16 8 8]
        wp_done

theorem nonZeroEncode_ok : EncodeNonZeroU64Correct := by
  intro value initial
  refine ⟨by decide, 3, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := nonZeroEncode_placed value initial
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_encode_nonzero_u64" = tcPl3.base := by
    have hlook : lookupBlockSym "rlp_encode_nonzero_u64" alloyRlpTierCMultiLib.blocks =
        some (3, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcPl3, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcPC3.rebase tcPl3.base (fun _ => none)) tcPl3.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (tierCCallSpec tcMpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (fun _ => encodeNonZeroU64Into value.toNat initial)))
  simpa only [Program.fnAddr_rebase, tcPC3_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
