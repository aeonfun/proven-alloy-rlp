module

public import CaseStudies.AlloyRlp.Spec.Top
public import ProofLib.GenPlacedFetches
public import ProofLib.SepLogic.Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

attribute [simp, arm64_norm, wp_norm] NonHeapProcPreserved

noncomputable def headerProg (pl : Placement) : Program := alloyRlpHeaderLib.program pl

def rawProg : Program :=
  { code := alloyRlpHeaderPlacedCode, symbols := alloyRlpHeaderText.symbols }
def headerTree : WordTree := word_tree_of% rawProg
theorem headerCode_eq : alloyRlpHeaderLib.text.code = headerTree.toBytes := rfl
theorem headerTree_size : headerTree.checkSize? = some 89 := rfl
def headerCharSyms : List (List Char × Nat) := sym_chars_of% rawProg
theorem headerSyms_eq :
    alloyRlpHeaderLib.text.symbols = toStringSymbols headerCharSyms := rfl
theorem headerSyms_fresh : allFreshCharSymbols headerCharSyms = true := by decide

gen_placed_fetches headerProg alloyRlpHeaderLib headerTree headerCode_eq headerTree_size
  [0 → 0x160]
gen_placed_fnOffs headerProg alloyRlpHeaderLib headerCharSyms headerSyms_eq headerSyms_fresh

@[simp] theorem headerProg_base (pl : Placement) : (headerProg pl).base = pl.base := rfl

theorem headerProg_rebase (pl : Placement) :
    (headerProg pl).rebase pl.base (fun _ => none) = alloyRlpHeaderLib.program pl := rfl

end CaseStudies.AlloyRlp.Proofs
