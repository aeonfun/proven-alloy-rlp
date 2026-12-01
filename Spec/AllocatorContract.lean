module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading
public import VerifiedLibraries.Mallocng.Spec.Top

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj Arm64.CType VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/-!
# The single explicit allocator premise

`AllocatorContract J mpl` mirrors the three stock mallocng entry contracts at the heap
extraction's sparse placement, not an axiom or a premise about Rust/RLP/vector growth. Consumers
must name the premise `hAlloc : AllocatorContract J mpl`. It includes neither interface facts
(those are separate proved properties of the concrete upstream interface) nor other entry points.

The clauses below reproduce `VerifiedLibraries.Mallocng.Spec.Top` literally. The equalities
`allocator*Spec_upstream` check the entire specifications, including all abnormal outcomes, rather
than just a hand-picked success case. The entry fields mirror
`MallocngTopFacts.entries_ok` / `MallocngPlacedEntryContracts` with an explicit loading adaptation:
stock blocks 4/13/3, no hooks, standard supervisor, and `withStockCL` over the retained stock
indices. The premise mentions only stock loading, not the extracted library's `CodeLoaded`.
`heapStockLoaded_of_extracted` discharges that restricted loading inside the transport proof.
Whole-stock `CodeLoaded` and whole-stock `Placeable` would be impossible here and are deliberately
not preconditions.

This is a restricted-loading allocator assumption, NOT a theorem obtained merely by applying
upstream `entries_ok`: that theorem requires whole-stock `Placeable` and loading. Changing a
loading precondition needs a proof, not just a direct-call graph. The stock-side certificate
`heapAllocatorStock_support_closed` checks all retained blocks' direct call/jump relocations
before any missing-target filtering, and `heapAllocatorStock_support_shape` excludes 2/10/21
while including 4/13/3. Thus no discarded block is silently required by that direct-call support.
These static checks and whole-spec equalities are not a full consistency model or a proof of
allocator execution; the latter remains exactly the single named `hAlloc` assumption.

OOM is not an unconditional success promise: oversized requests return null, leave the budget
unchanged, and in realloc preserve the old block. Physical/VA exhaustion is the distinct terminal
`.OutOfMemory` outcome governed by `MallocngOomCond`; upstream does NOT promise unchanged whole
machine state or a null return from that terminal outcome. No stronger guarantee is assumed here.

Lock domain is exactly upstream's: `MallocngEnv` contains `MallocngRuntime`, whose owned
`__libc.need_locks` byte is zero and whose page size is 4096. Thus these are single-threaded entry
contracts, not a new lock hypothesis, nor a claim about contended futex paths. Caller memory stays
in the arbitrary separating frame of `subroutine_ok`; allocation ownership is separating, so new
blocks cannot overlap writable caller memory. ABI return, SP/callee-saved preservation, termination,
and exclusion of panic/exit are the same `subroutine_ok`/`c_type_spec` obligations as upstream.
-/

/-- Clause-for-clause mirror of `mallocPlaced_entry_uncond_ok`'s `mallocngMallocSpec`. -/
c_type_spec allocatorMallocSpec (ctx J : MallocngIface) (ctx svc : State → State)
    (ctx γ : GhostName) (ctx A : VerifiedLibraries.Mallocng.MallocngAddrs) (load_addr _b)
    (req : u64) (sp : sp)
    (ghost tp brkStart : BitVec 64) (ghost b : MallocngBudget)
    (ghost ivs0 : List (BitVec 64 × Nat)) : (ret : ptr) where
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: exact request ceiling.
  let ok := decide (req.toNat ≤ MallocngMaxAllocSize)
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: unchanged budget on null.
  let b' := mallocngAllocBudget ok req.toNat b
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: size_t argument in x0.
  c_arg req : Val SizeT
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: null or owned, aligned, disjoint bytes.
  c_ret : Own (OptOwn (MallocngBlock J γ))
    (if ok then some (req.toNat, 16) else none)
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: runtime/locks, heap, no orphans, scratch.
  c_env (MallocngEnv J γ A tp brkStart b ivs0 s0 ∗ stackFrameAt sp mallocngStackBytes) ⇝
        (MallocngPostEnv J γ A tp brkStart b' ivs0 s0 sf ∗ stackFrameAt sp mallocngStackBytes)
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: process preservation and mapping delta.
  ensures_pure MallocngCallAccounting
    16 (MallocngStepBound (if ok then req.toNat else 0) b.peakCount) s0 sf
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: actual terminal physical/VA OOM.
  oom_when MallocngOomCond svc (if ok then req.toNat else 0) b.peakCount s0 sf

/-- Clause-for-clause mirror of `reallocPlaced_entry_ok`'s `mallocngReallocSpec`. -/
c_type_spec allocatorReallocSpec (ctx J : MallocngIface) (ctx svc : State → State)
    (ctx γ : GhostName) (ctx A : VerifiedLibraries.Mallocng.MallocngAddrs) (load_addr _b)
    (p : ptr) (newSize : u64) (sp : sp)
    (ghost oldBlk : Option (Nat × List (BitVec 8)))
    (ghost tp brkStart : BitVec 64) (ghost b : MallocngBudget)
    (ghost ivs0 : List (BitVec 64 × Nat)) : (ret : ptr) where
  -- reallocPlaced_entry_ok / mallocngReallocSpec: same exact request ceiling.
  let ok := decide (newSize.toNat ≤ MallocngMaxAllocSize)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: entire initialized old prefix, truncated to fit.
  let keptBs := ((oldBlk.map Prod.snd).getD []).take newSize.toNat
  -- reallocPlaced_entry_ok / mallocngReallocSpec: replacement accounting, unchanged on failure.
  let b' := mallocngReallocBudget ok oldBlk newSize.toNat b
  -- reallocPlaced_entry_ok / mallocngReallocSpec: consume old ownership ONLY on success.
  c_arg p : MutRef (CondOwn (OptOwn (MallocngInitBlock J γ))) (some oldBlk) ⇝
    (if ok then none else some oldBlk)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: size_t argument in x1.
  c_arg newSize : Val SizeT
  -- reallocPlaced_entry_ok / mallocngReallocSpec: null or new ownership with preserved prefix.
  c_ret : Own (OptOwn (MallocngInitBlock J γ))
    (if ok then some (newSize.toNat, keptBs) else none)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: same runtime/locks, no-orphans and scratch.
  c_env (MallocngEnv J γ A tp brkStart b ivs0 s0 ∗ stackFrameAt sp mallocngStackBytes) ⇝
        (MallocngPostEnv J γ A tp brkStart b' ivs0 s0 sf ∗ stackFrameAt sp mallocngStackBytes)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: exact upstream mapping allowance.
  ensures_pure MallocngCallAccounting
    16 (MallocngStepBound (if ok then newSize.toNat + MaxAlignedAllocAlign else 0) b.peakCount) s0 sf
  -- reallocPlaced_entry_ok / mallocngReallocSpec: no invented null/unchanged-state OOM promise.
  oom_when MallocngOomCond svc (if ok then newSize.toNat + MaxAlignedAllocAlign else 0) b.peakCount s0 sf

/-- Clause-for-clause mirror of `freePlaced_entry_ok`'s `mallocngFreeSpec`. -/
c_type_spec allocatorFreeSpec (ctx J : MallocngIface) (ctx γ : GhostName)
    (ctx A : VerifiedLibraries.Mallocng.MallocngAddrs) (load_addr _b)
    (p : ptr) (sp : sp)
    (ghost n : Nat) (ghost tp brkStart : BitVec 64) (ghost b : MallocngBudget)
    (ghost ivs0 : List (BitVec 64 × Nat)) where
  -- freePlaced_entry_ok / mallocngFreeSpec: release live cost/count; null preserves budget.
  let b' := mallocngFreeBudget (p == 0#64) n b
  -- freePlaced_entry_ok / mallocngFreeSpec: consume token AND bytes; free(NULL) owns emp.
  c_arg p : Own (MallocngFreeableBlock J γ) n
  -- freePlaced_entry_ok / mallocngFreeSpec: return heap/no-orphans/scratch, NOT the freed block.
  c_env (MallocngEnv J γ A tp brkStart b ivs0 s0 ∗ stackFrameAt sp mallocngStackBytes) ⇝
        (MallocngPostEnv J γ A tp brkStart b' ivs0 s0 sf ∗ stackFrameAt sp mallocngStackBytes)
  -- freePlaced_entry_ok / mallocngFreeSpec: zero new mappings; default onOom is False.
  ensures_pure MallocngCallAccounting 0 0 s0 sf

/-- Whole-spec shape check: no local clause strengthens or weakens upstream malloc. -/
theorem allocatorMallocSpec_upstream (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    allocatorMallocSpec J svc γ A = mallocngMallocSpec J svc γ A := rfl

/-- Whole-spec shape check, including the old-prefix and both failure outcomes. -/
theorem allocatorReallocSpec_upstream (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    allocatorReallocSpec J svc γ A = mallocngReallocSpec J svc γ A := rfl

/-- Whole-spec shape check, including free(NULL), release and the impossible OOM outcome. -/
theorem allocatorFreeSpec_upstream (J : MallocngIface)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    allocatorFreeSpec J γ A = mallocngFreeSpec J γ A := rfl

/-- The ONE explicit allocator hypothesis, exactly three real sparse stock-block entry contracts.
No field assumes decoder correctness, allocation success, extra locks, hooks, or caller facts. -/
structure AllocatorContract (J : MallocngIface) (mpl : MultiPlacement) : Prop where
  /-- Mirrors `MallocngPlacedEntryContracts.malloc_ok` / `mallocPlaced_entry_uncond_ok`,
  with restricted stock loading in place of whole-stock loading. -/
  malloc_ok : ∀ γ : GhostName,
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4)
      ((heapAllocatorSparsePlacement mpl).base 4)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorMallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 4)))
  /-- Mirrors `MallocngPlacedEntryContracts.realloc_ok` / `reallocPlaced_entry_ok`,
  with restricted stock loading in place of whole-stock loading. -/
  realloc_ok : ∀ γ : GhostName,
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13)
      ((heapAllocatorSparsePlacement mpl).base 13)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorReallocSpec J Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 13)))
  /-- Mirrors `MallocngPlacedEntryContracts.free_ok` / `freePlaced_entry_ok`,
  with restricted stock loading in place of whole-stock loading. -/
  free_ok : ∀ γ : GhostName,
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
      ((heapAllocatorSparsePlacement mpl).base 3)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 3)))

end CaseStudies.AlloyRlp
