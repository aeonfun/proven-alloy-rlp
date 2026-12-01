module

public import CaseStudies.AlloyRlp.Generated.AlloyRlpHeapPlacedObj
public import VerifiedLibraries.Mallocng.Spec.Top

/-!
Specification vocabulary for the reviewed allocator bundle. These seven
unchanged definitions formerly lived in Proofs/HeapAllocatorCode,
Proofs/HeapAllocatorSparse and Proofs/HeapAllocatorRestrictedLoading. Their
names, bodies, support lists, sparse placement and abnormal outcomes are
preserved verbatim; only their declaring module changes. Loading discharge
and all machine-code transport proofs remain in Proofs.
-/

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj VerifiedLibraries VerifiedLibraries.Mallocng

/-- Musl-local names and the errno alias change between extractions. This map is not
claimed injective on arbitrary strings; the certificates check the actual
relocation comparisons, including the linker's relaxation choices. -/
def heapAllocatorSym (s : String) : String :=
  if s = "___errno_location" then "__errno_location"
  else if s = "default_malloc" ∨ s = "nontrivial_free" ∨ s = "alloc_slot" ∨
      s = "debruijn32.4681" ∨ s = "med_cnt_tab" ∨ s = "small_cnt_tab" ∨
      s = "debruijn32.5048" then s ++ " [musl_heap]" else s

/-- Exact-length pairs (stock block, extracted block). Memcpy has four extra
padding bytes and is handled separately. The three absent stock blocks are
deliberately not assigned dummy addresses or assumed loaded. -/
def heapAllocatorBlocks : List (Nat × Nat) :=
  [(0, 42), (1, 56), (3, 43), (4, 44), (5, 45), (6, 46), (7, 47),
   (8, 48), (9, 49), (11, 50), (12, 51), (13, 52), (14, 53),
   (15, 54), (16, 55), (17, 57), (18, 58), (19, 59),
   (22, 61), (23, 62)]

def heapAllocatorStockIndices : List Nat := heapAllocatorBlocks.map Prod.fst ++ [20]

/-- Only retained indices have a corresponding extracted block. In particular,
the discarded blocks are not assigned a fictitious code address. -/
def heapAllocatorIndex (i : Nat) : Option Nat :=
  (heapAllocatorBlocks ++ [(20, 41)]).findSome? fun (p : Nat × Nat) =>
    if p.1 = i then some p.2 else none

/-- One global stock symbol/flag view. The fallback for an absent block is
irrelevant to the sparse loading theorem, which quantifies only retained
indices. This is not a full stock-library placement or ownership transport. -/
def heapAllocatorSparsePlacement (mpl : MultiPlacement) : MultiPlacement where
  base i := mpl.base ((heapAllocatorIndex i).getD 0)
  ρ s := alloyRlpHeapMultiLib.resolve mpl (heapAllocatorSym s)
  relax i := mpl.relax ((heapAllocatorIndex i).getD 0)
  b2b i := mpl.b2b ((heapAllocatorIndex i).getD 0)
  undefWeak s := mpl.undefWeak (heapAllocatorSym s)

/-- Loaded code for the stock blocks named by `L`, under the sparse stock view. Absent stock
blocks may appear in `L` only if their code really is loaded, so this is not a way to assume the
discarded blocks: it is the honest restriction of `mallocngLib.CodeLoaded` to a support list. -/
def heapStockLoaded (mpl : MultiPlacement) (L : List Nat) (m : Memory) : Prop :=
  ∀ i ∈ L, (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) i).CodeLoaded m

/-- The restricted analogue of the upstream `withCL`: the list-restricted loading fact is adjoined
to both the precondition and the postcondition, which is what keeps it available at every
intermediate cut point of a cross-block call chain. -/
def withStockCL (mpl : MultiPlacement) (L : List Nat) {α : Type} (spec : Spec α) : Spec α where
  pre x s0 := spec.pre x s0 ∗ ⌜heapStockLoaded mpl L s0.mem⌝
  post x s0 sf := spec.post x s0 sf ∗ ⌜heapStockLoaded mpl L sf.mem⌝
  onPanic := spec.onPanic
  onExit := spec.onExit
  onOom := spec.onOom

end CaseStudies.AlloyRlp.Proofs
