module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.BytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 33 alloyRlpMultiLib RlpPlaced 13 rebase rho sub [0 → 48]
def bytesLengthCharSyms := sym_chars_of% rlpProg33
theorem bytesLengthSyms_eq : rlpLib33.text.symbols = toStringSymbols bytesLengthCharSyms := rfl
theorem bytesLengthSyms_fresh : allFreshCharSymbols bytesLengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC33 rlpLib33 bytesLengthCharSyms bytesLengthSyms_eq bytesLengthSyms_fresh

arm64_proof_prelude

theorem bytesLength_placed [RlpPlaced] (bytes : List UInt8) :
    let prog := rlpPC33.rebase rlpPl33.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_bytes")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
          bytes [] (bytesLength bytes, []))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, a.input), (.x1, BitVec.ofNat 64 bytes.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp)
  have hb : bytes.length < 2^64 := by omega
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytes_nil]
  by_cases hn : bytes.length = 1
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
    by_cases hl : b.toNat < 128
    all_goals
      simp only [bytesLength, encodeBytes, hl, ↓reduceIte, List.map_cons,
        List.map_nil, List.length_cons, List.length_nil, pointsToBytesRO_cons,
        pointsToBytesRO_nil, sepConj_emp]
      wp_steps
      wp_done
  · have hm : bytesLength bytes = headerLength ⟨false, bytes.length⟩ + bytes.length := by
      simp only [bytesLength, encodeBytes_not_one bytes hn, List.length_append, headerLength]
    rw [hm]
    by_cases hs : bytes.length < 56
    · rw [headerLength_short false bytes.length hs]
      wp_steps
      wp_done
    · have hv : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by bv_arith
      have hz : (BitVec.ofNat 64 bytes.length).toNat ≠ 0 := by omega
      have hlog : bytes.length.log2 < 64 := (Nat.log2_lt (by omega)).2 hb
      have hshift := clz_bytes (BitVec.ofNat 64 bytes.length) hz
      simp only [hv] at hshift
      rw [headerLength_long false bytes.length (by omega)]
      wp_steps
      wp_done

theorem bytesLength_ok : BytesLengthCorrect := by
  intro bytes
  refine ⟨by decide, 33, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := bytesLength_placed bytes
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_length_bytes" = rlpPl33.base := by
    have hlook : lookupBlockSym "rlp_length_bytes" alloyRlpMultiLib.blocks = some (33, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl33, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC33.rebase rlpPl33.base (fun _ => none)) rlpPl33.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 bytes.length)])
        bytes [] (bytesLength bytes, [])))
  simpa only [Program.fnAddr_rebase, rlpPC33_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
