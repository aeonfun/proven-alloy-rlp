module

public import CaseStudies.AlloyRlp.Proofs.Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 20 alloyRlpMultiLib RlpPlaced 9 rebase rho sub [0 → 32]
def boolEncodeCharSyms := sym_chars_of% rlpProg20
theorem boolEncodeSyms_eq : rlpLib20.text.symbols = toStringSymbols boolEncodeCharSyms := rfl
theorem boolEncodeSyms_fresh : allFreshCharSymbols boolEncodeCharSyms = true := by decide
gen_placed_fnOffs rlpPC20 rlpLib20 boolEncodeCharSyms boolEncodeSyms_eq boolEncodeSyms_fresh

arm64_proof_prelude

theorem boolEncode_placed [RlpPlaced] (flag : BitVec 64) (initial : List UInt8) :
    let prog := rlpPC20.rebase rlpPl20.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_bool")
      (alloyRlpMultiLib.withCodeLoaded rlpMpl
        (callSpec rlpMpl
          (fun m => [(.x0, flag), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
          [] initial (encodeInto (encodeBool (flag != 0)) initial))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, flag), (.x1, a.output), (.x2, BitVec.ofNat 64 initial.length)],
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, flag) (by simp)
  have hx1 := hargs (.x1, a.output) (by simp)
  have hx2 := hargs (.x2, BitVec.ofNat 64 initial.length) (by simp)
  have hb : initial.length < 2^64 := by omega
  simp only [scratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  cases initial with
  | nil =>
    simp only [List.length_nil] at hx2
    have hm : encodeInto (encodeBool (flag != 0)) [] = (2^64 - 1, []) := by
      by_cases hf : flag = 0#64 <;> simp [encodeInto, encodeBool, hf]
    rw [hm]
    wp_steps
    wp_done
  | cons b tail =>
    have hpos : 0 < (b :: tail).length := by simp
    by_cases hf : flag = 0#64
    all_goals
      simp [encodeInto, encodeBool, hf, List.map_cons, pointsToBytes_cons]
      wp_steps
      wp_done

theorem boolEncode_ok : BoolEncodeCorrect := by
  intro flag initial
  refine ⟨by decide, 20, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpPlaced := ⟨mpl, hpl⟩
  have h := boolEncode_placed flag initial
  dsimp only at h
  have hf : alloyRlpMultiLib.fnAddr mpl "rlp_encode_bool" = rlpPl20.base := by
    have hlook : lookupBlockSym "rlp_encode_bool" alloyRlpMultiLib.blocks = some (20, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rlpPl20, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rlpPC20.rebase rlpPl20.base (fun _ => none)) rlpPl20.base
    (alloyRlpMultiLib.withCodeLoaded rlpMpl
      (callSpec rlpMpl
        (fun m => [(.x0, flag), (.x1, m.output), (.x2, BitVec.ofNat 64 initial.length)])
        [] initial (encodeInto (encodeBool (flag != 0)) initial)))
  simpa only [Program.fnAddr_rebase, rlpPC20_fnOff_0x0, BitVec.add_zero] using h

end CaseStudies.AlloyRlp.Proofs
