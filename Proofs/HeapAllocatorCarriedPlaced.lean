module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarried
public import VerifiedLibraries.Mallocng.Proofs.PlacedCode
public import ProofLib.GenPlacedFetches

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000

/-! ## A carried mirror of the ambient `MallocngMultiPlacement` interface

Porting the six upstream allocator bodies needs the datum the upstream class supplies: a
whole-library `Placeable` for the table the bodies are stated over. That is unsatisfiable for stock
`mallocngLib` at this extraction (`heapAllocator_sparse_no_whole_library_placeable`,
`heapAllocator_stock_codeLoaded_unsat`): three of its 24 blocks have no counterpart here.

It *is* satisfiable for `heapAllocatorCarried`, the stock-numbered table whose three omitted blocks
are blank placeholders (`HeapAllocatorSparsePlaceable`, `HeapAllocatorCarried`). This module
introduces that table's ambient class, field-for-field the same as `MallocngMultiPlacement`, so the
upstream per-block machinery can be re-elaborated with the carried library in place of stock
`mallocngLib`.

The class is stated over `heapAllocatorCarried` by name, exactly as the upstream class is stated over
`mallocngLib` by name. Nothing here assumes allocator behaviour: `placeable` is instantiated by the
proved `heapAllocatorCarried_placeable` from the extraction's own placement witness, and the
placement itself is the reviewed address view `heapAllocatorSparsePlacement`, not a new one. -/

/-- Ambient placement of the carried sub-library. This mirrors `MallocngMultiPlacement`
field-for-field, with `heapAllocatorCarried` in place of `mallocngLib`. -/
class HeapAllocatorCarriedPlacement where
  mpl : MultiPlacement
  svc : State → State
  placeable : heapAllocatorCarried.Placeable mpl
  svcValid : MallocngSvcValid svc

abbrev cmpl [HeapAllocatorCarriedPlacement] : MultiPlacement :=
  HeapAllocatorCarriedPlacement.mpl

abbrev csvc [HeapAllocatorCarriedPlacement] : State → State :=
  HeapAllocatorCarriedPlacement.svc

abbrev cbase [HeapAllocatorCarriedPlacement] (i : Nat) : BitVec 64 :=
  HeapAllocatorCarriedPlacement.mpl.base i

abbrev caddrs [HeapAllocatorCarriedPlacement] : Mallocng.MallocngAddrs :=
  mallocngAddrsOfPlacement HeapAllocatorCarriedPlacement.mpl

@[simp] theorem heapAllocatorCarried_blocks_length : heapAllocatorCarried.blocks.length = 24 :=
  heapAllocatorCarried_length

/-- **The class is inhabited** at every placement of the extraction: the carried table's
`Placeable` comes from the extracted witness alone, and the supervisor handler is the standard one. -/
theorem heapAllocatorCarriedPlacement_nonempty {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) :
    Nonempty HeapAllocatorCarriedPlacement :=
  ⟨{ mpl := heapAllocatorSparsePlacement mpl
     svc := Syscall.standard
     placeable := heapAllocatorCarried_placeable hp
     svcValid := mallocngSvcValid_standard }⟩

/-- Block `i` of the carried library, as a single-block library: the mirror of the upstream
`blkLib_bXX` definitions. -/
def heapCarriedBlockLib (i : Nat) : PlacedLib := heapAllocatorCarried.blockLib i

/-- The carried library's per-block placement: the mirror of the upstream `blkPl_bXX`. -/
def heapCarriedBlockPl [HeapAllocatorCarriedPlacement] (i : Nat) : Placement :=
  heapAllocatorCarried.blockPlacement cmpl i

/-- The per-block `Placeable` witness: the mirror of the upstream `blkPlaceable_bXX`, obtained here
by the generic `MultiPlacedLib.placeable_blockLib` from the class's whole-library witness. -/
theorem heapCarriedBlockPl_placeable [HeapAllocatorCarriedPlacement] (i : Nat) (hi : i < 24) :
    (heapCarriedBlockLib i).Placeable (heapCarriedBlockPl i) :=
  heapAllocatorCarried.placeable_blockLib (by simpa using hi)
    HeapAllocatorCarriedPlacement.placeable

@[simp] theorem heapCarriedBlockPl_base [HeapAllocatorCarriedPlacement] (i : Nat) :
    (heapCarriedBlockPl i).base = cbase i := rfl

@[simp] theorem heapCarriedBlockPl_ρ [HeapAllocatorCarriedPlacement] (i : Nat) (s : String) :
    (heapCarriedBlockPl i).ρ s = heapAllocatorCarried.resolve cmpl s := rfl

/-- Block `i` of the carried library placed under the class placement, with no hooks: the mirror of
the upstream `blkPC_bXX`. The supervisor handler is `program`'s default (`Syscall.standard`), which
is what `gen_block_fetches` emits for the carried block and what the extraction-edge bridging lemma
`heapAllocatorCarried_subroutine_ok_extracted` states its premise at. -/
def heapCarriedBlockPC [HeapAllocatorCarriedPlacement] (i : Nat) : Program :=
  (heapCarriedBlockLib i).program (heapCarriedBlockPl i)

/-- The hook-free form a `subroutine_ok` runs from, before the `.rebase` the upstream machinery
applies: the mirror of the upstream `blkPC0_bXX`. -/
def heapCarriedBlockPC0 [HeapAllocatorCarriedPlacement] (i : Nat) : Program :=
  (heapCarriedBlockLib i).program (heapCarriedBlockPl i)

/-- The carried library's block program at `i`, the mirror of `mallocngBlockProg`. -/
def heapCarriedBlockProg (mpl : MultiPlacement) (i : Nat) : Program :=
  heapAllocatorCarried.blockProgram mpl i (fun _ => none) (fun _ => none)

@[simp] theorem heapCarriedBlockPC_eq_prog [HeapAllocatorCarriedPlacement] (i : Nat) :
    heapCarriedBlockPC i = heapCarriedBlockProg cmpl i := rfl

/-- Rebase agreement: the class program and the block program differ only by the `.rebase` the
upstream step rules apply, matching `mallocngBlockProg_eq_bXX`. -/
theorem heapCarriedBlockProg_eq [HeapAllocatorCarriedPlacement] (i : Nat) :
    heapCarriedBlockProg cmpl i = (heapCarriedBlockPC i).rebase (cbase i) (fun _ => none) :=
  rfl

@[simp] theorem heapCarriedBlockPC_rebase_fetch [HeapAllocatorCarriedPlacement] (i : Nat)
    (b : BitVec 64) (X : String → Option (State → State)) (pc : BitVec 64) :
    ((heapCarriedBlockPC i).rebase b X).fetch pc = ((heapCarriedBlockPC0 i).rebase b X).fetch pc :=
  rfl

@[simp] theorem heapCarriedBlockPC_rebase_extern [HeapAllocatorCarriedPlacement] (i : Nat)
    (b : BitVec 64) (pc : BitVec 64) :
    ((heapCarriedBlockPC i).rebase b (fun _ => none)).externAt? pc = none :=
  externAt?_placedProgram_rebase_none (heapCarriedBlockLib i) (heapCarriedBlockPl i) csvc b pc

/-- `b` is the base of carried block `idx`, mirroring the upstream `BlkBase`.

`wp_steps`'s pair-step hook discharges the `b = <blkPl>.base` side condition by comparing against the
local hypothesis at *reducible* transparency. The per-block placements are marked `[reducible]` by
`gen_carried_reloc_steps` precisely so that `<blkPl>.base` reduces to this `cbase` form there. -/
abbrev CarriedBlkBase (idx : Nat) [HeapAllocatorCarriedPlacement] (b : BitVec 64) : Prop :=
  b = cbase idx

/-! ## `resolve` → `MallocngAddrs` bridges

Upstream `PlacedCode` proves, for every data symbol, both `<lib>.resolve mmpl sym = maddrs.<field>`
and `mmpl.ρ sym = maddrs.<field>` as `rfl` facts, so `wp_norm` can turn any relocation target into
the corresponding `mallocngAddrsOfPlacement` field. The body proofs depend on that: a pair step
installs `(<pl>).ρ sym` in the post-state and the next `wp_step` matches it against `maddrs.<field>`
in the context. The carried mirrors live here, next to `caddrs`, so every carried module has them.
Note `caddrs` is *by definition* `mallocngAddrsOfPlacement mpl`, which makes each bridge `rfl`. -/

@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_size_classes [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__malloc_size_classes" = caddrs.sizeClasses := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_debruijn4681 [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "debruijn32.4681" = caddrs.debruijnFree := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_med_cnt_tab [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "med_cnt_tab" = caddrs.medCntTab := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_small_cnt_tab [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "small_cnt_tab" = caddrs.smallCntTab := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_debruijn5048 [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "debruijn32.5048" = caddrs.debruijnAlloc := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_ctx [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__malloc_context" = caddrs.ctx := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_libc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__libc" = caddrs.libc := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_lock [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__malloc_lock" = caddrs.lock := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_replaced [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__malloc_replaced" = caddrs.replaced := rfl
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_aaReplaced [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__aligned_alloc_replaced" = caddrs.aaReplaced := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_cmpl_ρ_ctx [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "__malloc_context" = caddrs.ctx := rfl

end CaseStudies.AlloyRlp.Proofs
