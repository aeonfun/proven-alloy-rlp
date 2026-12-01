module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBridgeClosed
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorFreeShim
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSparse
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import ProofLib.Hoare.Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng

/-! ## Transporting a block contract from the sparse stock view to the extracted block

`HeapAllocatorSparse` already establishes, for every retained stock block, that the sparse view's
placed code is *byte-identical* to the corresponding extracted block's placed code and sits at the
same base.

What this module adds is the step that turns those facts into a usable theorem: `subroutine_ok`
observes a program only through `(base, code)` and `(externAt?, svc)`, so a contract proved over the
sparse stock block is a contract over the extracted block, with no hypothesis beyond the
same-block correspondences already proved. Nothing about allocator behaviour, hooks or ownership is
assumed: both programs are hook-free and share the `svc` handler by construction.

This is the reduction the residual obligation needs. The final theorem
`heapExtractedAllocatorContract_of_allocatorContract` consumes one named `hAlloc` premise and
supplies the three distinct upstream-shaped extracted-entry contracts. The generic same-spec
lemmas preceding it remain useful transport facts: each retained stock block and its extracted
partner are the same code at the same address. -/

/-- `subroutine_ok` depends only on the program's base, code, hooks and `svc` handler. The
`CodeLoaded` premise is transferred between the two programs by `Program.CodeLoaded.of_base_code`,
and the run itself by `Steps.of_sameHooks`, so no property of either program's symbol table,
overrides or stub list is needed beyond the assumed equalities. -/
theorem subroutine_ok_of_same_base_code {P Q : Program} {entry : BitVec 64}
    {α : Type} {spec : Spec α}
    (hb : Q.base = P.base) (hc : Q.code = P.code)
    (hext : ∀ pc, Q.externAt? pc = P.externAt? pc) (hsvc : Q.svc = P.svc)
    (h : subroutine_ok Q entry spec) : subroutine_ok P entry spec := by
  refine subroutine_ok_iff.2 fun x R s0 hpc hrun hpre hsp => ?_
  have hr := (subroutine_ok_iff.1 h) x R s0 hpc hrun hpre hsp
  rw [reaches_outcome_iff] at hr ⊢
  intro hclP
  obtain ⟨sf, hsteps, hout⟩ :=
    hr (Program.CodeLoaded.of_base_code hclP hb hc)
  exact ⟨sf, Steps.of_sameHooks hext hsvc hsteps, hout⟩

/-- The corresponding extracted block's program is the sparse stock block's program under the
same base and with the same code, so a `subroutine_ok` proved for the sparse stock block holds for
the extracted block.

This needs only the pairing in `heapAllocatorBlocks`, the same certificate
`heapAllocator_sparse_patched` is proved from; no loading premise is required, because the two
placed programs agree on `base` and `code` outright. -/
theorem heapAllocator_sparse_subroutine_ok {mpl : MultiPlacement} (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) {entry : BitVec 64} {α : Type} {spec : Spec α}
    (h : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) entry spec) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl k) entry spec := by
  have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hi := hs.1
  refine subroutine_ok_of_same_base_code (P := alloyRlpHeapMultiLib.blockProgram mpl k)
    (Q := mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) ?_ ?_ ?_ ?_ h
  · exact heapAllocator_sparse_base mpl i k hi
  · exact heapAllocator_sparse_patched mpl i k hik
  · intro pc
    simp only [MultiPlacedLib.externAt?_blockProgram_none]
  · rfl

/-- The pairing facts the reduction needs, checked against the actual relocation tables: stock
`malloc` (block `4`) pairs with extracted block `44`, stock `realloc` (`13`) with `52`, and stock
`free` (`3`) with `43`. These are the same pairs `heapAllocatorBlocks` records. -/
theorem heapAllocatorEntry_pairing :
    (4, 44) ∈ heapAllocatorBlocks ∧ (13, 52) ∈ heapAllocatorBlocks ∧
      (3, 43) ∈ heapAllocatorBlocks ∧
      heapAllocatorIndex 4 = some 44 ∧ heapAllocatorIndex 13 = some 52 ∧
      heapAllocatorIndex 3 = some 43 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The three extracted entries of the residual obligation receive their contracts from the
sparse stock statements at blocks `4` (`malloc`), `13` (`realloc`) and `3` (`free`).

Nothing here assumes allocator behaviour. It converts the extracted-block obligation into the
sparse stock-block obligation, which is the form the stock library's own code supports, and it
lands exactly on the entry bases `heapPl44`/`heapPl52`/`heapPl43` that
`heapVecU8_finish_to_malloc`, `heapVecU8_finish_to_realloc` and `heapVecU8_free_request` stop at. -/
theorem heapAllocatorEntries_of_sparse [RlpHeapPlaced] {spec : Spec Unit}
    (h4 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 4)
      ((heapAllocatorSparsePlacement heapMpl).base 4) spec)
    (h13 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 13)
      ((heapAllocatorSparsePlacement heapMpl).base 13) spec)
    (h3 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 3)
      ((heapAllocatorSparsePlacement heapMpl).base 3) spec) :
    (subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 44) heapPl44.base spec) ∧
      (subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 52) heapPl52.base spec) ∧
      (subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 43) heapPl43.base spec) := by
  obtain ⟨hik4, hik13, hik3, hi4, hi13, hi3⟩ := heapAllocatorEntry_pairing
  have hb4 : (heapAllocatorSparsePlacement heapMpl).base 4 = heapPl44.base :=
    heapAllocator_sparse_base heapMpl 4 44 hi4
  have hb13 : (heapAllocatorSparsePlacement heapMpl).base 13 = heapPl52.base :=
    heapAllocator_sparse_base heapMpl 13 52 hi13
  have hb3 : (heapAllocatorSparsePlacement heapMpl).base 3 = heapPl43.base :=
    heapAllocator_sparse_base heapMpl 3 43 hi3
  refine ⟨?_, ?_, ?_⟩
  · rw [← hb4]
    exact heapAllocator_sparse_subroutine_ok 4 44 hik4 h4
  · rw [← hb13]
    exact heapAllocator_sparse_subroutine_ok 13 52 hik13 h13
  · rw [← hb3]
    exact heapAllocator_sparse_subroutine_ok 3 43 hik3 h3

/-- Generic common-spec version of the reduction: three extracted-entry contracts hold as soon
as the corresponding sparse stock-block statements hold for every placement (`∀ mpl`).

This is the precise reduction: the extracted-block obligation is not weakened, it is *moved* to the
stock blocks `4`/`13`/`3` of the sparse view. The actual distinct malloc/realloc/free specifications
are instantiated by `heapExtractedAllocatorContract_of_allocatorContract` below. -/
theorem heapExtractedAllocatorContract_of_sparse {spec : MultiPlacement → Spec Unit}
    (h4 : ∀ mpl : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4)
        ((heapAllocatorSparsePlacement mpl).base 4) (spec mpl))
    (h13 : ∀ mpl : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13)
        ((heapAllocatorSparsePlacement mpl).base 13) (spec mpl))
    (h3 : ∀ mpl : MultiPlacement,
      subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
        ((heapAllocatorSparsePlacement mpl).base 3) (spec mpl)) :
    ∀ mpl : MultiPlacement,
      (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) (mpl.base 44) (spec mpl)) ∧
        (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 52) (mpl.base 52) (spec mpl)) ∧
        (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 43) (mpl.base 43) (spec mpl)) := by
  obtain ⟨hik4, hik13, hik3, hi4, hi13, hi3⟩ := heapAllocatorEntry_pairing
  intro mpl
  have hb4 : (heapAllocatorSparsePlacement mpl).base 4 = mpl.base 44 :=
    heapAllocator_sparse_base mpl 4 44 hi4
  have hb13 : (heapAllocatorSparsePlacement mpl).base 13 = mpl.base 52 :=
    heapAllocator_sparse_base mpl 13 52 hi13
  have hb3 : (heapAllocatorSparsePlacement mpl).base 3 = mpl.base 43 :=
    heapAllocator_sparse_base mpl 3 43 hi3
  refine ⟨?_, ?_, ?_⟩
  · rw [← hb4]
    exact heapAllocator_sparse_subroutine_ok 4 44 hik4 (h4 mpl)
  · rw [← hb13]
    exact heapAllocator_sparse_subroutine_ok 13 52 hik13 (h13 mpl)
  · rw [← hb3]
    exact heapAllocator_sparse_subroutine_ok 3 43 hik3 (h3 mpl)

/-- **Why the upstream entry contracts still cannot be reused after the transport.**

Every upstream placed entry statement is wrapped in `withCL`, whose precondition carries
`⌜mallocngLib.CodeLoaded mpl s0.mem⌝` for the **whole 24-block stock library** (and whose
postcondition carries it again). That whole-library fact is unsatisfiable here, for every placement,
under the sparse view:

* the sparse view sends the absent stock block `2` (`calloc`) to the `getD 0` fallback
  (`heapAllocator_absent_fallback`), i.e. to `mpl.base 0`;
* so a loaded stock `calloc` would put byte `0xfd` at `mpl.base 0`
  (`heap_stock_calloc_codeLoaded_base_byte`);
* but the extracted library's own block `0` puts byte `0x0b` at `mpl.base 0`
  (`heap_codeLoaded_base_byte`).

A byte cannot be both, so no memory simultaneously loads the whole stock library under the sparse
view and the extracted library. The transport reduction above therefore cannot be fed by the
upstream `withCL` statements: a replacement must supply the three entry contracts *without* the
whole-library stock `CodeLoaded`, which is precisely what placing them at the sparse stock blocks
lets it do, since `subroutine_ok_of_same_base_code` needs only base/code agreement. -/
theorem heapAllocator_stock_codeLoaded_unsat {mpl : MultiPlacement} {m : Memory}
    (hP : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (hQ : mallocngLib.CodeLoaded (heapAllocatorSparsePlacement mpl) m) : False := by
  have hAbs := heapAllocator_absent_fallback mpl
  have hP0 : (alloyRlpHeapMultiLib.blockPlacement mpl 0).base = mpl.base 0 := rfl
  have hRlp : m.read8 (mpl.base 0) = 0x0b#8 := by
    rw [← hP0]
    exact heap_codeLoaded_base_byte hP
  have hStock : m.read8 ((heapAllocatorSparsePlacement mpl).base 2) = 0xfd#8 :=
    heap_stock_calloc_codeLoaded_base_byte (mpl := heapAllocatorSparsePlacement mpl) hQ
  rw [hAbs.1, hRlp] at hStock
  exact absurd hStock (by decide)

/-- The rebased extracted block program and the multi-block program of that block are the same
program: `heapPCN` is block `N`'s library placed at `heapPlN`, whose base is the multi-placement's
block base, and the rebase only restates that base and re-selects the already-`none` hooks. -/
theorem heapPC44_rebase_eq [RlpHeapPlaced] : heapPC44.rebase heapPl44.base (fun _ => none)
    = alloyRlpHeapMultiLib.blockProgram heapMpl 44 := rfl
theorem heapPC52_rebase_eq [RlpHeapPlaced] : heapPC52.rebase heapPl52.base (fun _ => none)
    = alloyRlpHeapMultiLib.blockProgram heapMpl 52 := rfl
theorem heapPC43_rebase_eq [RlpHeapPlaced] : heapPC43.rebase heapPl43.base (fun _ => none)
    = alloyRlpHeapMultiLib.blockProgram heapMpl 43 := rfl

/-- **The composition-ready form.** For each of the three allocator entries the decoder calls, a
`subroutine_ok` over the *rebased extracted block program* `heapPC44`/`heapPC52`/`heapPC43` at the
block's own base follows from the sparse stock statement, with no hypothesis beyond that statement.

The rebased program is what the existing decoder cutpoints (`heapVecU8_finish_to_malloc`,
`heapVecU8_finish_to_realloc`, `heapVecU8_free_request`) and the generated `wp` machinery work
with, so this is the form a composition consumes. -/
theorem heapAllocatorRebased_of_sparse [RlpHeapPlaced] {spec : Spec Unit}
    (h4 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 4)
      ((heapAllocatorSparsePlacement heapMpl).base 4) spec)
    (h13 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 13)
      ((heapAllocatorSparsePlacement heapMpl).base 13) spec)
    (h3 : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 3)
      ((heapAllocatorSparsePlacement heapMpl).base 3) spec) :
    (subroutine_ok (heapPC44.rebase heapPl44.base (fun _ => none)) heapPl44.base spec) ∧
      (subroutine_ok (heapPC52.rebase heapPl52.base (fun _ => none)) heapPl52.base spec) ∧
      (subroutine_ok (heapPC43.rebase heapPl43.base (fun _ => none)) heapPl43.base spec) := by
  obtain ⟨h44, h52, h43⟩ := heapAllocatorEntries_of_sparse h4 h13 h3
  exact ⟨heapPC44_rebase_eq ▸ h44, heapPC52_rebase_eq ▸ h52, heapPC43_rebase_eq ▸ h43⟩

/-- The converse of `heapAllocator_sparse_subroutine_ok`: an extracted-block contract transports
back to the sparse stock block, since the two placed programs agree on base and code. -/
theorem heapAllocator_sparse_subroutine_ok_iff {mpl : MultiPlacement} (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) {entry : BitVec 64} {α : Type} {spec : Spec α} :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) entry spec ↔
      subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl k) entry spec := by
  have hs := List.all_eq_true.mp heapAllocator_sparse_certificates (i, k) hik
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  have hi := hs.1
  constructor
  · exact heapAllocator_sparse_subroutine_ok i k hik
  · intro h
    refine subroutine_ok_of_same_base_code (Q := alloyRlpHeapMultiLib.blockProgram mpl k)
      (P := mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i) ?_ ?_ ?_ ?_ h
    · exact (heapAllocator_sparse_base mpl i k hi).symm
    · exact (heapAllocator_sparse_patched mpl i k hik).symm
    · intro pc
      simp only [MultiPlacedLib.externAt?_blockProgram_none]
    · rfl

/-- **The reduction is exact, not a weakening.** For each of the three allocator entries, the
extracted-block contract holds *iff* the sparse stock-block contract holds. So the residual
obligation of `decode_vec_u8` is neither strengthened nor weakened by moving it to the stock
blocks; it is the same requirement, stated where the stock library's code lives. -/
theorem heapAllocatorEntries_of_sparse_iff [RlpHeapPlaced] {spec : Spec Unit} :
    (subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 4)
        ((heapAllocatorSparsePlacement heapMpl).base 4) spec ↔
      subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 44) heapPl44.base spec) ∧
      (subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 13)
        ((heapAllocatorSparsePlacement heapMpl).base 13) spec ↔
      subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 52) heapPl52.base spec) ∧
      (subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement heapMpl) 3)
        ((heapAllocatorSparsePlacement heapMpl).base 3) spec ↔
      subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 43) heapPl43.base spec) := by
  obtain ⟨hik4, hik13, hik3, hi4, hi13, hi3⟩ := heapAllocatorEntry_pairing
  have hb4 : (heapAllocatorSparsePlacement heapMpl).base 4 = heapPl44.base :=
    heapAllocator_sparse_base heapMpl 4 44 hi4
  have hb13 : (heapAllocatorSparsePlacement heapMpl).base 13 = heapPl52.base :=
    heapAllocator_sparse_base heapMpl 13 52 hi13
  have hb3 : (heapAllocatorSparsePlacement heapMpl).base 3 = heapPl43.base :=
    heapAllocator_sparse_base heapMpl 3 43 hi3
  refine ⟨?_, ?_, ?_⟩
  · rw [hb4]; exact heapAllocator_sparse_subroutine_ok_iff 4 44 hik4
  · rw [hb13]; exact heapAllocator_sparse_subroutine_ok_iff 13 52 hik13
  · rw [hb3]; exact heapAllocator_sparse_subroutine_ok_iff 3 43 hik3

/-! ## The explicit allocator premise, at the actual extracted entries

The earlier generic reduction uses one arbitrary `Spec Unit` at all three entries. The real
allocator obligation has three different argument/ghost types and three different specifications.
State it here with those exact types; do not replace it by a caller success predicate.
-/

/-- The extracted allocator obligation, with upstream malloc/realloc/free pre/postconditions and
only the extraction's loading fact. No RLP export contract is changed by this definition. -/
def heapExtractedAllocatorContract (J : MallocngIface) (mpl : MultiPlacement) : Prop :=
  ∀ γ : GhostName,
    (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 44) (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (ToBaseSpec.toSpec (allocatorMallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))) (mpl.base 44)))) ∧
    (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 52) (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (ToBaseSpec.toSpec (allocatorReallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))) (mpl.base 52)))) ∧
    (subroutine_ok (alloyRlpHeapMultiLib.blockProgram mpl 43) (mpl.base 43)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (ToBaseSpec.toSpec (allocatorFreeSpec J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))) (mpl.base 43))))

/-- Single allocator boundary: ONE named premise supplies exactly the extracted allocator
obligation. Restricted stock loading is derived from the extracted image inside this proof;
byte-identical program transport then supplies the actual entries. No assumption about Rust
decode, vector growth, OOM handling, or any other non-allocator block is added. -/
theorem heapExtractedAllocatorContract_of_allocatorContract
    {J : MallocngIface} {mpl : MultiPlacement} (hAlloc : AllocatorContract J mpl) :
    heapExtractedAllocatorContract J mpl := by
  intro γ
  have hb4 := heapAllocator_sparse_base mpl 4 44 (by decide)
  have hb13 := heapAllocator_sparse_base mpl 13 52 (by decide)
  have hb3 := heapAllocator_sparse_base mpl 3 43 (by decide)
  have h4 := heapAllocator_sparse_subroutine_ok 4 44 (by decide)
    (withStockCL_of_extracted (hAlloc.malloc_ok γ))
  have h13 := heapAllocator_sparse_subroutine_ok 13 52 (by decide)
    (withStockCL_of_extracted (hAlloc.realloc_ok γ))
  have h3 := heapAllocator_sparse_subroutine_ok 3 43 (by decide)
    (withStockCL_of_extracted (hAlloc.free_ok γ))
  simpa only [hb4, hb13, hb3] using And.intro h4 (And.intro h13 h3)

end CaseStudies.AlloyRlp.Proofs
