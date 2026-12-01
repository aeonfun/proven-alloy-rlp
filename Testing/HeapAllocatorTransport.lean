module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTransport

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The pairing the transport reduction uses, checked on the actual extracted relocation tables:
stock `malloc` (4) ↔ extracted 44, stock `realloc` (13) ↔ 52, stock `free` (3) ↔ 43. -/
example : (4, 44) ∈ heapAllocatorBlocks := by decide
example : (13, 52) ∈ heapAllocatorBlocks := by decide
example : (3, 43) ∈ heapAllocatorBlocks := by decide
example : heapAllocatorIndex 4 = some 44 := by decide
example : heapAllocatorIndex 13 = some 52 := by decide
example : heapAllocatorIndex 3 = some 43 := by decide

/- The sparse view puts each paired stock block at exactly the extracted block's base, which is
what makes the transported contract land on the decoder's real allocator cutpoints. -/
example (mpl : MultiPlacement) :
    (heapAllocatorSparsePlacement mpl).base 4 = mpl.base 44 :=
  heapAllocator_sparse_base mpl 4 44 (by decide)
example (mpl : MultiPlacement) :
    (heapAllocatorSparsePlacement mpl).base 13 = mpl.base 52 :=
  heapAllocator_sparse_base mpl 13 52 (by decide)
example (mpl : MultiPlacement) :
    (heapAllocatorSparsePlacement mpl).base 3 = mpl.base 43 :=
  heapAllocator_sparse_base mpl 3 43 (by decide)

/- The transport lemma is usable in the direction the composition needs: a contract over the
sparse stock block becomes a contract over the extracted block, at the same entry address. -/
example {mpl : MultiPlacement} {entry : BitVec 64} {spec : Spec Unit}
    (h : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4) entry spec) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) entry spec :=
  heapAllocator_sparse_subroutine_ok 4 44 (by decide) h

example {mpl : MultiPlacement} {entry : BitVec 64} {spec : Spec Unit}
    (h : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13) entry spec) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 52) entry spec :=
  heapAllocator_sparse_subroutine_ok 13 52 (by decide) h

example {mpl : MultiPlacement} {entry : BitVec 64} {spec : Spec Unit}
    (h : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3) entry spec) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 43) entry spec :=
  heapAllocator_sparse_subroutine_ok 3 43 (by decide) h

/- The base/code transport is not vacuous: it is stated for genuinely different programs, and its
conclusion is the same statement about the same code at the same address. -/
example {P Q : Program} {entry : BitVec 64} {spec : Spec Unit}
    (hb : Q.base = P.base) (hc : Q.code = P.code)
    (hext : ∀ pc, Q.externAt? pc = P.externAt? pc) (hsvc : Q.svc = P.svc)
    (h : subroutine_ok Q entry spec) : subroutine_ok P entry spec :=
  subroutine_ok_of_same_base_code hb hc hext hsvc h

/- The reduction reaches the exact three entries of the residual obligation. Read off the
conclusion type: extracting the three components gives contracts at `mpl.base 44/52/43`, which are
`heapPl44.base`/`heapPl52.base`/`heapPl43.base`. -/
example {mpl : MultiPlacement} {spec : MultiPlacement → Spec Unit}
    (h4 : ∀ n : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement n) 4)
        ((heapAllocatorSparsePlacement n).base 4) (spec n))
    (h13 : ∀ n : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement n) 13)
        ((heapAllocatorSparsePlacement n).base 13) (spec n))
    (h3 : ∀ n : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement n) 3)
        ((heapAllocatorSparsePlacement n).base 3) (spec n)) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) (mpl.base 44) (spec mpl) :=
  (heapExtractedAllocatorContract_of_sparse h4 h13 h3 mpl).1

/- The whole-stock-library `CodeLoaded` that the upstream `withCL` entry statements carry is
unsatisfiable under the sparse view: `calloc`'s head byte and the extraction's block-zero head byte
disagree at the same address. -/
example {mpl : MultiPlacement} {m : Memory}
    (hP : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (hQ : mallocngLib.CodeLoaded (heapAllocatorSparsePlacement mpl) m) : False :=
  heapAllocator_stock_codeLoaded_unsat hP hQ

/- The composition-ready form lands on exactly the rebased program the decoder's cutpoints use:
`heapPC44`/`heapPC52`/`heapPC43` at their own bases. -/
example [RlpHeapPlaced] : heapPC44.rebase heapPl44.base (fun _ => none)
    = alloyRlpHeapMultiLib.blockProgram heapMpl 44 := rfl
example [RlpHeapPlaced] : heapPC52.rebase heapPl52.base (fun _ => none)
    = alloyRlpHeapMultiLib.blockProgram heapMpl 52 := rfl
example [RlpHeapPlaced] : heapPC43.rebase heapPl43.base (fun _ => none)
    = alloyRlpHeapMultiLib.blockProgram heapMpl 43 := rfl

example [RlpHeapPlaced] {spec : Spec Unit}
    (h4 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 4)
      ((heapAllocatorSparsePlacement heapMpl).base 4) spec)
    (h13 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 13)
      ((heapAllocatorSparsePlacement heapMpl).base 13) spec)
    (h3 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 3)
      ((heapAllocatorSparsePlacement heapMpl).base 3) spec) :
    subroutine_ok (heapPC44.rebase heapPl44.base (fun _ => none)) heapPl44.base spec :=
  (heapAllocatorRebased_of_sparse h4 h13 h3).1

/- The transport is a bijection at the level of `subroutine_ok`: nothing is lost or gained by
moving between the sparse stock block and the extracted block. -/
example {mpl : MultiPlacement} {entry : BitVec 64} {spec : Spec Unit}
    (h : subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) entry spec) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4) entry spec :=
  (heapAllocator_sparse_subroutine_ok_iff 4 44 (by decide)).2 h

/- Hence the residual obligation is *exactly* relocated, not weakened. -/
example [RlpHeapPlaced] {spec : Spec Unit} :
    (subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 4)
        ((heapAllocatorSparsePlacement heapMpl).base 4) spec ↔
      subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 44) heapPl44.base spec) :=
  (heapAllocatorEntries_of_sparse_iff (spec := spec)).1

end CaseStudies.AlloyRlp.Testing
