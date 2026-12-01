module

public import CaseStudies.AlloyRlp.Proofs.Placed
public import CaseStudies.AlloyRlp.Proofs.ListModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 36 alloyRlpMultiLib RlpPlaced 21 rebase rho sub [0 → 80]
def listLengthCharSyms := sym_chars_of% rlpProg36
theorem listLengthSyms_eq : rlpLib36.text.symbols = toStringSymbols listLengthCharSyms := rfl
theorem listLengthSyms_fresh : allFreshCharSymbols listLengthCharSyms = true := by decide
gen_placed_fnOffs rlpPC36 rlpLib36 listLengthCharSyms listLengthSyms_eq listLengthSyms_fresh

def listLengthLoopSpec (vs : List (BitVec 64)) (acc : Nat) : Spec (BitVec 64) where
  pre := fun p s =>
    ⌜s.readReg64 .x0 = p ∧ s.readReg64 .x8 = BitVec.ofNat 64 acc ∧
      s.readReg64 .x9 = BitVec.ofNat 64 (8 * vs.length) ∧ s.readReg64 .x10 = 9#64⌝ ∗
      pointsToBytesRO p ((u64Slice vs).map UInt8.toBitVec)
  post := fun p s0 s =>
    ⌜s.readReg64 .x0 =
      BitVec.ofNat 64 (headerLength ⟨true, acc + u64PayloadLength vs⟩ +
        (acc + u64PayloadLength vs)) ∧ NonHeapProcPreserved s0 s⌝ ∗
      pointsToBytesRO p ((u64Slice vs).map UInt8.toBitVec)

end CaseStudies.AlloyRlp.Proofs
