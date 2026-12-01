module

public import CaseStudies.AlloyRlp.Proofs.FixedEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches tc 11 alloyRlpTierCMultiLib RlpTierCPlaced 53 rebase rho sub [0 → 208]
def fixedEncodeCharSyms := sym_chars_of% tcProg11
theorem fixedEncodeSyms_eq : tcLib11.text.symbols = toStringSymbols fixedEncodeCharSyms := rfl
theorem fixedEncodeSyms_fresh : allFreshCharSymbols fixedEncodeCharSyms = true := by decide
gen_placed_fnOffs tcPC11 tcLib11 fixedEncodeCharSyms fixedEncodeSyms_eq fixedEncodeSyms_fresh

theorem fixedEncode_memcpy_cross [RlpTierCPlaced] :
    subroutine_ok (tcPC11.rebase tcPl11.base (fun _ => none)) (tcMpl.base 12)
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl nonHeapMemcpySpec) :=
  tc_memcpy_any _ (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)

@[simp, arm64_norm, wp_norm] theorem fixedEncode_memcpy_address [RlpTierCPlaced] :
    tcPl11.ρ "memcpy" = tcMpl.base 12 := by
  have h : lookupBlockSym "memcpy" alloyRlpTierCMultiLib.blocks = some (12, 0) := by decide
  simp [tcPl11, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem fixedEncode_call [RlpTierCPlaced] (off : BitVec 64) :
    tcPl11.base + off + (tcMpl.base 12 - tcPl11.base - off) = tcMpl.base 12 := by bv_lin

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

macro "fixed_restore " m:ident : tactic =>
  `(tactic| (
    rw [memRegion_split_sub ($m).sp 4096 4024 72,
      memRegion_split_sub ($m).sp 72 12 60, memRegion_split_sub ($m).sp 60 11 49,
      memRegion_split_sub ($m).sp 49 1 48, memRegion_split_sub ($m).sp 48 8 40,
      memRegion_split_sub ($m).sp 40 8 32, memRegion_split_sub ($m).sp 32 8 24,
      memRegion_split_sub ($m).sp 24 8 16, memRegion_split_sub ($m).sp 16 8 8]
    wp_done))

macro "fixed_tail " m:ident initial:ident src:ident hsrc:ident
    dst:ident hdst:ident n:term:max hlength:ident copied:ident hcopied:ident
    hwire:ident hfold:ident : tactic =>
  `(tactic| (
    by_cases hfit : $n ≤ ($initial).length
    all_goals
      wp_cut_codeLoaded
      wp_steps
      repeat' (wp_step; wp_steps)
      wp_conv_pre => rw [fixed_copy $dst $src $hdst $hsrc, $hfold:ident]
      apply SepWP.done
      · wp_norm_lhs
      · wp_norm_lhs
      intro hcl_copy
    · sep_frame_apply (SepWP.weaken_left
        (output_prefix_memRegion ($m).output (($initial).map UInt8.toBitVec)
          $n (by simpa only [List.length_map] using hfit)))
      have hsplit := pointsToBytes_take_drop (($m).sp - 72#64) $n $copied (by omega)
      wp_conv_pre => rw [hsplit]
      have htake : (($copied).take $n).length = $n := by simp only [List.length_take]; omega
      wp_call fixedEncode_memcpy_cross
        (($m).output, ($m).sp - 72#64, ($copied).take $n)
      wp_steps
      repeat' (wp_step; wp_steps)
      apply SepWP.bytes_join (($m).sp - 72#64)
        (($m).sp - 72#64 + BitVec.ofNat 64 $n) $copied
        (xs := ($copied).take $n) (ys := ($copied).drop $n)
        (hb := by rw [htake])
        (heq := List.take_append_drop $n $copied)
      apply SepWP.bytes_memRegion (($m).sp - 60#64) 11 (hn := $hsrc)
      apply SepWP.bytes_memRegion (($m).sp - 72#64) 12 (hn := $hcopied)
      simp only [encodeInto, $hlength:ident, hfit, ↓reduceIte, List.map_append,
        ← List.map_drop, $hwire:ident]
      simp only [pointsToBytes_append, htake]
      fixed_restore $m
    · simp only [encodeInto, $hlength:ident, hfit, ↓reduceIte]
      apply SepWP.bytes_memRegion (($m).sp - 60#64) 11 (hn := $hsrc)
      apply SepWP.bytes_memRegion (($m).sp - 72#64) 12 (hn := $hcopied)
      fixed_restore $m))

theorem fixedEncode_short [RlpTierCPlaced] (value : BitVec 64) (initial : List UInt8)
    (hs : value.toNat < 128) :
    let prog := tcPC11.rebase tcPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_fixed_size_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl
          (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
          [] initial (fun _ => encodeFixedSizeU64Into value.toNat initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, value), (.x1, a.output),
      (.x2, BitVec.ofNat 64 initial.length)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hx2 := hargs (.x2, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hlength : (encodeU64 value.toNat).length = 1 := u64Length_short _ hs
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj,
    encodeFixedSizeU64Into]
  wp_conv_pre =>
    rw [memRegion_split_sub a.sp 4096 4024 72, memRegion_split_sub a.sp 72 12 60,
      memRegion_split_sub a.sp 60 11 49, memRegion_split_sub a.sp 49 1 48]
  apply SepWP.memRegion_bytes (a.sp - 60#64) 11
  intro src hsrc
  apply SepWP.memRegion_bytes (a.sp - 72#64) 12
  intro dst hdst
  have hzval : value.toNat = 0 ↔ value = 0#64 := by bv_arith
  by_cases hz : value = 0#64
  all_goals
    have hwire : (encodeU64 value.toNat).map UInt8.toBitVec =
        [if value = 0#64 then 128#8 else BitVec.truncate 8 value] := by
      rw [encodeU64_short _ hs]
      simp [hzval, hz, encode_byte_ofNat]
    let copied := (if value = 0#64 then 128#8 else BitVec.truncate 8 value) :: src
    have hcopied : copied.length = 12 := by simp only [copied, List.length_cons, hsrc]
    have hfold : (if value = 0#64 then 128#8 else BitVec.truncate 8 value) :: src = copied := rfl
    have hwire' : (encodeU64 value.toNat).map UInt8.toBitVec = copied.take 1 := by
      simp [hwire, copied]
    simp only [hz, ↓reduceIte] at hwire hwire' hfold
    fixed_tail a initial src hsrc dst hdst 1 hlength copied hcopied hwire' hfold


theorem fixedEncode_long [RlpTierCPlaced] (value : BitVec 64) (initial : List UInt8)
    (hs : 128 ≤ value.toNat) :
    let prog := tcPC11.rebase tcPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_fixed_size_u64")
      (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
        (tierCCallSpec tcMpl
          (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
          [] initial (fun _ => encodeFixedSizeU64Into value.toNat initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, value), (.x1, a.output),
      (.x2, BitVec.ofNat 64 initial.length)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, value) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hx2 := hargs (.x2, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  have hz : value ≠ 0#64 := by
    intro he; subst value; simp at hs
  have hnz : value.toNat ≠ 0 := by omega
  have hlog : value.toNat.log2 < 64 := (Nat.log2_lt hnz).2 value.isLt
  let k := 7 - value.toNat.log2 / 8
  have hk : k ≤ 7 := by omega
  have hwidth : value.toNat.log2 / 8 + 1 = 8 - k := by omega
  have hlength : (encodeU64 value.toNat).length = 9 - k := by
    have h := u64Length_long value hs
    dsimp only [u64Length] at h
    omega
  have hclz : value.clz >>> 3 = BitVec.ofNat 64 k := clz_bytes value hnz
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj,
    encodeFixedSizeU64Into]
  wp_conv_pre => rw [memRegion_split_sub a.sp 4096 4024 72,
    memRegion_split_sub a.sp 72 8 64, memRegion_split_sub a.sp 64 4 60,
    memRegion_split_sub a.sp 60 11 49, memRegion_split_sub a.sp 49 1 48]
  apply SepWP.memRegion_bytes (a.sp - 60#64) 11
  intro oldsrc holdsrc
  apply SepWP.memRegion_bytes (a.sp - 64#64) 4
  intro padding hpadding
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have hcall : tcPl11.base + 84#64 + (tcMpl.base 12 - tcPl11.base - 84#64) =
      tcMpl.base 12 := by bv_lin
  try simp only [hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  have hsrclen : (unpack64 (rev64 value)).length = 8 := rfl
  have hdl : ((unpack64 (rev64 value)).drop k).length = 8 - k := by
    rw [List.length_drop, hsrclen]
  have hsource := pointsToBytes_take_drop (a.sp - 72#64) k (unpack64 (rev64 value))
    (by rw [hsrclen]; omega)
  wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (a.sp - 72#64) (rev64 value), hsource]
  sep_frame_apply (SepWP.weaken_left
    (output_prefix_memRegion (a.sp - 60#64) oldsrc (8 - k) (by omega)))
  apply MultiPlacedLib.seq_codeLoaded (mid := tcPl11.base + 88#64) hcl_m
  wp_call fixedEncode_memcpy_cross
    (a.sp - 60#64, a.sp - 72#64 + BitVec.ofNat 64 k, (unpack64 (rev64 value)).drop k)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_first
  apply SepWP.bytes_join (a.sp - 72#64) (a.sp - 72#64 + BitVec.ofNat 64 k)
    (unpack64 (rev64 value))
    (xs := (unpack64 (rev64 value)).take k) (ys := (unpack64 (rev64 value)).drop k)
    (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
    (heq := List.take_append_drop k (unpack64 (rev64 value)))
  let dst := unpack64 (rev64 value) ++ padding
  have hdst : dst.length = 12 := by simp only [dst, List.length_append, hsrclen, hpadding]
  apply SepWP.bytes_join (a.sp - 72#64) (a.sp - 64#64) dst
    (xs := unpack64 (rev64 value)) (ys := padding) (hb := by simp [hsrclen]; bv_lin)
    (heq := rfl)
  let src := (unpack64 (rev64 value)).drop k ++ oldsrc.drop (8 - k)
  have hsrc : src.length = 11 := by
    simp only [src, List.length_append, List.length_drop, hsrclen, holdsrc]; omega
  apply SepWP.bytes_join (a.sp - 60#64) (a.sp - 60#64 + BitVec.ofNat 64 (8 - k)) src
    (xs := (unpack64 (rev64 value)).drop k) (ys := oldsrc.drop (8 - k))
    (hb := by rw [hdl]) (heq := rfl)
  let copied := BitVec.ofNat 8 (128 + (8 - k)) :: src
  have hcopied : copied.length = 12 := by simp only [copied, List.length_cons, hsrc]
  have hfold : BitVec.zeroExtend 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (8#64 - BitVec.ofNat 64 k)) |||
        18446743528248704896#64) :: src = copied := by
    change _ :: src = BitVec.ofNat 8 (128 + (8 - k)) :: src
    congr 1
    bv_bits
  have hwire : (encodeU64 value.toNat).map UInt8.toBitVec = copied.take (9 - k) := by
    rw [encodeU64_long_bytes value hs, hwidth]
    have hcount : 9 - k = (8 - k) + 1 := by omega
    simp [copied, src, hcount, List.take_append, hdl, List.take_of_length_le, k]
  fixed_tail a initial src hsrc dst hdst (9 - k) hlength copied hcopied hwire hfold

theorem fixedEncode_ok : EncodeFixedSizeU64Correct := by
  intro value initial
  refine ⟨by decide, 11, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCPlaced := ⟨mpl, hpl⟩
  have h := if hs : value.toNat < 128 then fixedEncode_short value initial hs
    else fixedEncode_long value initial (by omega)
  dsimp only at h
  have hf : alloyRlpTierCMultiLib.fnAddr mpl "rlp_encode_fixed_size_u64" = tcPl11.base := by
    have hlook : lookupBlockSym "rlp_encode_fixed_size_u64" alloyRlpTierCMultiLib.blocks =
        some (11, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, tcPl11, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (tcPC11.rebase tcPl11.base (fun _ => none)) tcPl11.base
    (alloyRlpTierCMultiLib.withCodeLoaded tcMpl
      (tierCCallSpec tcMpl
        (fun m => [(.x0, value), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (fun _ => encodeFixedSizeU64Into value.toNat initial)))
  simpa only [Program.fnAddr_rebase, tcPC11_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
