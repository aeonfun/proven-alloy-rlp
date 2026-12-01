module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 19 alloyRlpMultiLib RlpPlaced 11 rebase rho sub [0 → 40]
def array32EncodeCharSyms := sym_chars_of% rlpProg19
theorem array32EncodeSyms_eq : rlpLib19.text.symbols = toStringSymbols array32EncodeCharSyms := rfl
theorem array32EncodeSyms_fresh : allFreshCharSymbols array32EncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC19 rlpLib19 array32EncodeCharSyms array32EncodeSyms_eq array32EncodeSyms_fresh

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem array32Encode_placed [RlpPlaced] (bytes initial : List UInt8) :
    let prog := rlpPC19.rebase rlpPl19.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_array32")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, m.input), (.x1, m.output),
            (.x2, BitVec.ofNat 64 initial.length)])
          bytes initial (encodeInto (encodeArray32 bytes) initial) (bytes.length = 32))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈
      [(.x0, a.input), (.x1, a.output), (.x2, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hx2 := hargs (.x2, BitVec.ofNat 64 initial.length) (by simp)
  have hlen : bytes.length = 32 := by assumption
  have hb : initial.length < 2^64 := by omega
  have hm : encodeArray32 bytes = 160 :: bytes := by
    simp [encodeArray32, encodeBytes_short bytes (by omega) (by omega), hlen]
  simp only [scratchBytes, inputBytes]
  by_cases hfit : 33 ≤ initial.length
  · obtain ⟨w0, w1, w2, w3, hwords, hp⟩ := exists_unpack64_of_length_32
      (bs := bytes.map UInt8.toBitVec) (by simpa only [List.length_map] using hlen)
    refine SepWP.weaken_pre
      (sepConj_mono_right (sepConj_mono_left
        (output_prefix_memRegion a.output (initial.map UInt8.toBitVec) 33
          (by simpa only [List.length_map] using hfit)))) ?_
    wp_conv_pre => simp only [sepConj_assoc]
    wp_conv_pre =>
      rw [memRegion_split a.output 1 32 (by decide),
        memRegion_split (a.output + 1#64) 8 24 (by decide),
        memRegion_split (a.output + 1#64 + 8#64) 8 16 (by decide),
        memRegion_split (a.output + 1#64 + 8#64 + 8#64) 8 8 (by decide)]
      simp only [hwords, pointsToBytesRO_append, unpack64_length, List.length_append,
        Nat.reduceAdd, ← pointsTo64RO_eq_pointsToBytesRO, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [encodeInto, hm, List.length_cons, hlen, hfit, ↓reduceIte,
      List.map_append, List.map_cons, pointsToBytes_append, pointsToBytes_cons,
      List.length_map, ← List.map_drop]
    rw [hp (a.output + 1#64)]
    simp only [hwords, pointsToBytesRO_append, unpack64_length, List.length_append,
      Nat.reduceAdd, ← pointsTo64RO_eq_pointsToBytesRO, BitVec.add_assoc, BitVec.reduceAdd]
    wp_done
  · simp only [encodeInto, hm, List.length_cons, hlen, hfit, ↓reduceIte]
    wp_steps
    wp_done

theorem array32Encode_ok : Array32EncodeCorrect := by
  intro bytes initial
  refine ⟨by decide, 19, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := array32Encode_placed bytes initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_encode_array32" = rlpPl19.base := by
    have hlook : lookupBlockSym "rlp_encode_array32" alloyRlpMultiLib.blocks = some (19, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl19, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC19.rebase rlpPl19.base (fun _ => none)) rlpPl19.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, m.input), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        bytes initial (encodeInto (encodeArray32 bytes) initial) (bytes.length = 32)))
  simpa only [Program.fnAddr_rebase, rlpPC19_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
