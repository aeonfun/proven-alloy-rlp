module

public import CaseStudies.AlloyRlp.Proofs.U64Placed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches rlp 13 alloyRlpMultiLib RlpPlaced 2 rebase rho sub [0 → 4]
def exactU64ExportCharSyms := sym_chars_of% rlpProg13
theorem exactU64ExportSyms_eq : rlpLib13.text.symbols = toStringSymbols exactU64ExportCharSyms := rfl
theorem exactU64ExportSyms_fresh : allFreshCharSymbols exactU64ExportCharSyms = true := by decide
gen_placed_fnOffs rlpPC13 rlpLib13 exactU64ExportCharSyms exactU64ExportSyms_eq exactU64ExportSyms_fresh

end CaseStudies.AlloyRlp.Proofs
