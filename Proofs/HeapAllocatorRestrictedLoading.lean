module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorEntryClosure
public import ProofLib.Hoare.Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## Restricted loader for the stock allocator blocks

The upstream `mallocng` entry proofs (`PlacedMallocEntryProof`, `PlacedReallocProof`,
`PlacedFreeEntryProof` and the ~60 files they import) are stated over the ambient class
`MallocngMultiPlacement`, and every one of them carries
`mallocngLib.CodeLoaded mmpl` — loaded code for **all 24** stock blocks — in the precondition of
`withCL` and in the postcondition of each cross-block call.

That whole-library fact is unsatisfiable against the extracted RLP object
(`heapAllocator_stock_codeLoaded_unsat`): the stock library's block `2` (`calloc`) and block `10`
(`__malloc_allzerop`) and block `21` (`memset`) have no counterpart in the extraction, so no
memory loads them at the stock view's addresses.

What the decoder's three allocator entries actually need is much weaker, and it *is* available:
loaded code for the stock blocks that are paired with extracted code. `heapAllocator_sparse_codeLoaded`
already derives exactly that, per index, from the extracted library's own `CodeLoaded`.

This module therefore provides the restricted replacement for the loading half of the upstream
interface, so an entry proof can be carried over with only its loading hypothesis changed:

* `heapStockLoaded mpl L m` — the list-restricted loaded-code predicate;
* `heapStockLoaded_of_extracted` — it holds for the paired stock indices, unconditionally in `m`,
  from the extracted `CodeLoaded` (no new hypothesis);
* `heapStockLoaded_of_extracted_closure` — the same at the exact index list of each entry closure;
* `withStockCL` / `withStockCL_to_withCodeLoaded` — the restricted analogue of `withCL`, whose
  postcondition copy is exactly what a `wp_call` chain needs to keep the fact alive;
* `heapStockLoaded_of_keepsFrozen` — the fact survives any real execution;
* `heapStockLoaded_single` / `heapStockLoaded_weaken` — projection and list monotonicity;
* `heapStock_subroutine_ok_of_block` — the restricted `subroutine_ok_block_to_block`: carrying a
  block's contract across to a caller that only knows the restricted fact at that block.

Nothing here assumes allocator behaviour. `heapStockLoaded` is a *memory* predicate derived from
the real extracted image; the three excluded stock blocks stay excluded, and their absence is a
proved fact (`heapEntryClosure_absent_unreachable`), not an assumption. -/

/-- The full stock library's loading *is* the restricted predicate at the full index list, so the
restriction is a genuine generalisation rather than a different notion of loading. -/
theorem heapStockLoaded_full {mpl : MultiPlacement} {m : Memory}
    (h : ∀ i < mallocngLib.blocks.length,
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded m) :
    heapStockLoaded mpl (List.range mallocngLib.blocks.length) m :=
  fun i hi => h i (List.mem_range.mp hi)

/-- **The bridge.** Every paired stock index has its code loaded in the extracted memory, from the
extracted library's own `CodeLoaded` alone. This is the fact the upstream proofs wanted from the
whole-library hypothesis, obtained without it. -/
theorem heapStockLoaded_of_extracted {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    heapStockLoaded mpl heapAllocatorStockIndices m :=
  heapAllocator_sparse_codeLoaded hh

/-- The bridge at an arbitrary support list contained in the paired indices: no weaker and no
stronger than what the extraction supplies. -/
theorem heapStockLoaded_of_subset {mpl : MultiPlacement} {m : Memory} {L : List Nat}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (hL : L.all (fun i => heapAllocatorStockIndices.contains i) = true) :
    heapStockLoaded mpl L m := by
  intro i hi
  exact heapStockLoaded_of_extracted hh i
    (List.all_eq_true.mp hL i hi |> List.contains_iff_mem.mp)

/-- Loading survives any real execution: code memory is frozen by `Steps`. -/
theorem heapStockLoaded_of_keepsFrozen {mpl : MultiPlacement} {m m' : Memory} {L : List Nat}
    (h : heapStockLoaded mpl L m) (hk : m.KeepsFrozen m') : heapStockLoaded mpl L m' :=
  fun i hi => (h i hi).of_keepsFrozen hk

/-- Weakening to a sub-list: a larger loaded support implies any smaller one. -/
theorem heapStockLoaded_weaken {mpl : MultiPlacement} {m : Memory} {L L' : List Nat}
    (h : heapStockLoaded mpl L m) (hsub : ∀ i ∈ L', i ∈ L) : heapStockLoaded mpl L' m :=
  fun i hi => h i (hsub i hi)

/-- Projection at a single block, which is the form each cross-block call consumes. -/
theorem heapStockLoaded_single {mpl : MultiPlacement} {m : Memory} {L : List Nat} {i : Nat}
    (h : heapStockLoaded mpl L m) (hi : i ∈ L) :
    (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded m :=
  h i hi

/-- The union of two loaded supports is loaded. -/
theorem heapStockLoaded_append {mpl : MultiPlacement} {m : Memory} {L L' : List Nat}
    (h : heapStockLoaded mpl L m) (h' : heapStockLoaded mpl L' m) :
    heapStockLoaded mpl (L ++ L') m := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact h i hi
  · exact h' i hi

/-- The restricted loaded-code fact at each entry's own closure, obtained from the extraction with
no extra hypothesis. `heapEntryClosure_decoder_subset` says every closure member is paired, so the
support list is honest. -/
theorem heapStockLoaded_of_extracted_closure {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (entries : List Nat)
    (hsub : (heapEntryClosure entries).all
      (fun i => heapAllocatorStockIndices.contains i) = true) :
    heapStockLoaded mpl (heapEntryClosure entries) m :=
  heapStockLoaded_of_subset hh hsub

/-- The extracted inputs of a closure are *extracted* block indices; what the port needs is that
each of them is paired with stock code, which `heapEntryClosure_decoder_subset` already supplies. -/
theorem heapStockLoaded_of_extracted_extractedClosure {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (entries : List Nat)
    (_hsub : (heapEntryClosure entries).all (fun i => heapPairedBlocks.contains i) = true) :
    heapStockLoaded mpl heapAllocatorStockIndices m :=
  heapStockLoaded_of_extracted hh

/-- The decoder's three allocator entries need loading only on the 19 paired stock blocks, which
the extraction supplies with no extra hypothesis. -/
theorem heapStockLoaded_decoder {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    heapStockLoaded mpl (heapAllocatorBlocks.map Prod.fst ++ [20]) m :=
  heapStockLoaded_of_extracted hh

/-- Dropping the postcondition copy yields the restricted `withCodeLoaded`, exactly as
`withCL_to_withCodeLoaded` does upstream. -/
theorem withStockCL_to_withCodeLoaded {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {L : List Nat} {spec : Spec α}
    (h : subroutine_ok prog entry (withStockCL mpl L spec)) :
    subroutine_ok prog entry
      { spec with pre := fun x s0 => spec.pre x s0 ∗ ⌜heapStockLoaded mpl L s0.mem⌝ } := by
  refine subroutine_ok_mono h (fun _ _ _ hp => hp) (fun x R s0 sf hq => ?_)
  refine Satisfies.mono ?_ hq
  dsimp only [withStockCL]
  rw [sepConj_assoc]
  exact sepConj_mono_right (Entails.pure_left fun _ => Entails.refl R)

/-- Discharge restricted stock loading from the caller's extracted image inside the proof,
not inside the allocator assumption. Only the normal-return loading copy is dropped; panic,
exit and terminal OOM predicates are unchanged. -/
theorem withStockCL_of_extracted {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {spec : Spec α}
    (h : subroutine_ok prog entry (withStockCL mpl heapAllocatorStockIndices spec)) :
    subroutine_ok prog entry (alloyRlpHeapMultiLib.withCodeLoaded mpl spec) := by
  refine subroutine_ok_mono (withStockCL_to_withCodeLoaded h) ?_
    (fun _ _ _ _ hp => hp)
  intro x R s0 hp
  change s0.mem ⊨ (spec.pre x s0 ∗ ⌜alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hp
  change s0.mem ⊨ (spec.pre x s0 ∗ ⌜heapStockLoaded mpl heapAllocatorStockIndices s0.mem⌝) ∗ R
  have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
  rw [rotate, satisfies_sepConj_pure] at hp ⊢
  exact ⟨hp.1, heapStockLoaded_of_extracted hp.2⟩

/-- The restricted post-fact is a pure proposition about the return memory, so a `withStockCL` proof
supplies the loading needed by the *next* cross-block call: this is the step that makes an entry
chain composable under list-restricted loading, exactly as `withCL`'s postcondition copy does
upstream. -/
theorem withStockCL_post_yields_pre {x : Unit} {s0 sf : State} {mpl : MultiPlacement}
    {L : List Nat} {spec : Spec Unit} (hm : sf.mem ⊨ (withStockCL mpl L spec).post x s0 sf) :
    heapStockLoaded mpl L sf.mem := by
  have hm' : sf.mem ⊨ spec.post x s0 sf ∗ ⌜heapStockLoaded mpl L sf.mem⌝ := hm
  rw [sepConj_comm, satisfies_pure_sepConj] at hm'
  exact hm'.1

/-- Under the extraction, the whole restricted-loading pre-fact is *derivable*, so a caller never
has to assume it: this closes the loop between `withStockCL`'s precondition and
`heapStockLoaded_of_extracted`. -/
theorem withStockCL_pre_discharge {α : Type} {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) {spec : Spec α} (x : α) (s0 : State)
    (hs : s0.mem = m) (hp : m ⊨ spec.pre x s0) :
    s0.mem ⊨ (withStockCL mpl heapAllocatorStockIndices spec).pre x s0 := by
  subst hs
  dsimp only [withStockCL]
  rw [sepConj_comm, satisfies_pure_sepConj]
  exact ⟨heapStockLoaded_of_extracted hh, hp⟩

/-- **The cross-block transport under restricted loading.** A contract proved on a callee program
`Q`, whose precondition needs only the restricted loading of one index `j`, carries to any caller
program `P` agreeing on hooks and `svc`, as long as the caller holds the restricted fact for `j`.

This is the restricted analogue of `MultiPlacedLib.subroutine_ok_of_block`. Its loading premise is
supplied by `heapStockLoaded_of_extracted`, i.e. by the real extracted image, so it needs no
whole-library hypothesis; and because `withStockCL` re-adjoins the fact to the postcondition, the
next cross-block call in a chain is immediately composable. -/
theorem heapStock_subroutine_ok_of_block {α : Type} {P : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} {L : List Nat} {j : Nat} {src : Spec α}
    (hj : j ∈ L)
    (hcall : subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) j)
      entry (withStockCL mpl L src))
    (hext : ∀ pc,
      (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) j).externAt? pc =
        P.externAt? pc)
    (hsvc : (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) j).svc = P.svc) :
    subroutine_ok P entry (withStockCL mpl L src) := by
  simp only [subroutine_ok_iff, reaches_outcome_iff] at hcall ⊢
  intro x R s0 hpc hrun hpre hsp _
  have hpre' : s0.mem ⊨ (src.pre x s0 ∗ ⌜heapStockLoaded mpl L s0.mem⌝) ∗ R := hpre
  -- Rotate the loading conjunct to the end so `satisfies_sepConj_pure` applies.
  have hrot : (src.pre x s0 ∗ ⌜heapStockLoaded mpl L s0.mem⌝) ∗ R =
      (src.pre x s0 ∗ R) ∗ ⌜heapStockLoaded mpl L s0.mem⌝ := by ac_rfl
  have hLd : heapStockLoaded mpl L s0.mem :=
    ((satisfies_sepConj_pure _ _ _).mp (hrot ▸ hpre')).2
  obtain ⟨sf, hsteps, hout⟩ :=
    hcall x R s0 hpc hrun hpre' hsp (heapStockLoaded_single hLd hj)
  exact ⟨sf, Steps.of_sameHooks hext hsvc hsteps, hout⟩

end CaseStudies.AlloyRlp.Proofs
