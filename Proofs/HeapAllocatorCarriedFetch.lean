module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSteps

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 0
set_option maxRecDepth 2000000

/-! ## Per-block declarations for the carried library

The upstream `decl_core_block` is fixed to stock `mallocngLib` and the upstream class, and its output
is what the body proofs' `wp_steps` scripts consume by name (`blkPC_b05`, `blkLib_b05`,
`blkCodeEq_b05`, and the `pairStep`/`rebase_fetch` lemmas at every offset). This module produces the
same declaration family for the carried table through `gen_block_fetches`, which *is* library- and
class-generic, so the ported scripts keep their shape.

Blocks `2` (`calloc`), `10` (`__malloc_allzerop`) and `21` (`memset`) are omitted: the extraction does
not carry them and no proof here executes them. -/

abbrev heapCarriedMpl [HeapAllocatorCarriedPlacement] : MultiPlacement :=
  HeapAllocatorCarriedPlacement.mpl

gen_block_fetches heapCarried 0 heapAllocatorCarried HeapAllocatorCarriedPlacement 3 rebase rho sub [0 → 8]
gen_block_fetches heapCarried 1 heapAllocatorCarried HeapAllocatorCarriedPlacement 15 rebase rho sub [0 → 56]
gen_block_fetches heapCarried 3 heapAllocatorCarried HeapAllocatorCarriedPlacement 1 rebase rho sub [0 → 0]
gen_block_fetches heapCarried 4 heapAllocatorCarried HeapAllocatorCarriedPlacement 1 rebase rho sub [0 → 0]
gen_block_fetches heapCarried 5 heapAllocatorCarried HeapAllocatorCarriedPlacement 300 rebase rho sub [0 → 1196]
gen_block_fetches heapCarried 6 heapAllocatorCarried HeapAllocatorCarriedPlacement 215 rebase rho sub [0 → 856]
gen_block_fetches heapCarried 7 heapAllocatorCarried HeapAllocatorCarriedPlacement 190 rebase rho sub [0 → 756]
gen_block_fetches heapCarried 8 heapAllocatorCarried HeapAllocatorCarriedPlacement 590 rebase rho sub [0 → 2356]
gen_block_fetches heapCarried 9 heapAllocatorCarried HeapAllocatorCarriedPlacement 278 rebase rho sub [0 → 1108]
gen_block_fetches heapCarried 11 heapAllocatorCarried HeapAllocatorCarriedPlacement 22 rebase rho sub [0 → 84]
gen_block_fetches heapCarried 12 heapAllocatorCarried HeapAllocatorCarriedPlacement 188 rebase rho sub [0 → 748]
gen_block_fetches heapCarried 13 heapAllocatorCarried HeapAllocatorCarriedPlacement 1 rebase rho sub [0 → 0]
gen_block_fetches heapCarried 14 heapAllocatorCarried HeapAllocatorCarriedPlacement 252 rebase rho sub [0 → 1004]
gen_block_fetches heapCarried 15 heapAllocatorCarried HeapAllocatorCarriedPlacement 1 rebase rho sub [0 → 0]
gen_block_fetches heapCarried 16 heapAllocatorCarried HeapAllocatorCarriedPlacement 46 rebase rho sub [0 → 180]
gen_block_fetches heapCarried 17 heapAllocatorCarried HeapAllocatorCarriedPlacement 18 rebase rho sub [0 → 68]
gen_block_fetches heapCarried 18 heapAllocatorCarried HeapAllocatorCarriedPlacement 36 rebase rho sub [0 → 140]
gen_block_fetches heapCarried 19 heapAllocatorCarried HeapAllocatorCarriedPlacement 14 rebase rho sub [0 → 52]
gen_block_fetches heapCarried 20 heapAllocatorCarried HeapAllocatorCarriedPlacement 99 rebase rho sub [0 → 392]
gen_block_fetches heapCarried 22 heapAllocatorCarried HeapAllocatorCarriedPlacement 70 rebase rho sub [0 → 276]
gen_block_fetches heapCarried 23 heapAllocatorCarried HeapAllocatorCarriedPlacement 23 rebase rho sub [0 → 88]

-- Relocation step lemmas (pairStep, addLo12, LDST) for every carried block, emitted with the
-- carried class in the statements.
gen_carried_reloc_steps heapCarried 0 3
gen_carried_reloc_steps heapCarried 1 15
gen_carried_reloc_steps heapCarried 3 1
gen_carried_reloc_steps heapCarried 4 1
gen_carried_reloc_steps heapCarried 5 300
gen_carried_reloc_steps heapCarried 6 215
gen_carried_reloc_steps heapCarried 7 190
gen_carried_reloc_steps heapCarried 8 590
gen_carried_reloc_steps heapCarried 9 278
gen_carried_reloc_steps heapCarried 11 22
gen_carried_reloc_steps heapCarried 12 188
gen_carried_reloc_steps heapCarried 13 1
gen_carried_reloc_steps heapCarried 14 252
gen_carried_reloc_steps heapCarried 15 1
gen_carried_reloc_steps heapCarried 16 46
gen_carried_reloc_steps heapCarried 17 18
gen_carried_reloc_steps heapCarried 18 36
gen_carried_reloc_steps heapCarried 19 14
gen_carried_reloc_steps heapCarried 20 99
gen_carried_reloc_steps heapCarried 22 70
gen_carried_reloc_steps heapCarried 23 23

end CaseStudies.AlloyRlp.Proofs
