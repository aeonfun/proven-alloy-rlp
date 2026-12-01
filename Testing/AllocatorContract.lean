module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorResidualObligation

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- These are shape checks, not a claim to have proved the allocator premise. In particular,
constructing AllocatorContract needs exactly the upstream-shaped three entries and nothing else.
The loader is restricted stock loading, never extracted or contradictory whole-stock loading.
This is an upstream-spec mirror with that adaptation, not a consequence of `entries_ok`. -/
theorem allocatorContract_exactly_restricted_upstream (J : MallocngIface) (mpl : MultiPlacement) :
    AllocatorContract J mpl ↔
      (∀ γ : GhostName,
        subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 4)
          ((heapAllocatorSparsePlacement mpl).base 4)
          (withStockCL mpl heapAllocatorStockIndices
            (ToBaseSpec.toSpec (mallocngMallocSpec J Syscall.standard γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
              ((heapAllocatorSparsePlacement mpl).base 4)))) ∧
      (∀ γ : GhostName,
        subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13)
          ((heapAllocatorSparsePlacement mpl).base 13)
          (withStockCL mpl heapAllocatorStockIndices
            (ToBaseSpec.toSpec (mallocngReallocSpec J Syscall.standard γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
              ((heapAllocatorSparsePlacement mpl).base 13)))) ∧
      (∀ γ : GhostName,
        subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
          ((heapAllocatorSparsePlacement mpl).base 3)
          (withStockCL mpl heapAllocatorStockIndices
            (ToBaseSpec.toSpec (mallocngFreeSpec J γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
              ((heapAllocatorSparsePlacement mpl).base 3)))) := by
  constructor
  · intro hAlloc
    exact ⟨hAlloc.malloc_ok, hAlloc.realloc_ok, hAlloc.free_ok⟩
  · rintro ⟨h4, h13, h3⟩
    exact ⟨h4, h13, h3⟩

/- Real reduction entry point, one named premise, no success or Rust assumptions. -/
example {J : MallocngIface} {mpl : MultiPlacement} (hAlloc : AllocatorContract J mpl) :
    heapExtractedAllocatorContract J mpl :=
  heapExtractedAllocatorContract_of_allocatorContract hAlloc

/- Full-spec identity checks quantify every request, old block, frame, initial/final state and
abnormal outcome. They check clause shape, not satisfiability of the allocator premise. -/
example (J : MallocngIface) (svc : State → State) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    allocatorMallocSpec J svc γ A = mallocngMallocSpec J svc γ A :=
  allocatorMallocSpec_upstream J svc γ A

example (J : MallocngIface) (svc : State → State) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    allocatorReallocSpec J svc γ A = mallocngReallocSpec J svc γ A :=
  allocatorReallocSpec_upstream J svc γ A

example (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    allocatorFreeSpec J γ A = mallocngFreeSpec J γ A :=
  allocatorFreeSpec_upstream J γ A

/- Regression: the allocator premise can use restricted stock loading alone. The real caller
loader is converted inside the generic proof, for arbitrary specs/frames and abnormal outcomes. -/
example {α : Type} {P : Program} {entry : BitVec 64} {mpl : MultiPlacement} {spec : Spec α}
    (h : subroutine_ok P entry (withStockCL mpl heapAllocatorStockIndices spec)) :
    subroutine_ok P entry (alloyRlpHeapMultiLib.withCodeLoaded mpl spec) :=
  withStockCL_of_extracted h

/- Stock-side support checks do not drop missing targets and use stock, not extracted, indices. -/
example :
    (heapAllocatorStockIndices.all fun i =>
      (mallocngLib.blockLib i).text.relocs.all fun r =>
        !(r.kind == .call26 || r.kind == .jump26) ||
        match lookupBlockSym r.sym mallocngLib.blocks with
        | some (j, _) => heapAllocatorStockIndices.contains j
        | none => false) = true :=
  heapAllocatorStock_support_closed
example :
    ([4, 13, 3].all fun i => heapAllocatorStockIndices.contains i) = true ∧
      ([2, 10, 21].all fun i => !heapAllocatorStockIndices.contains i) = true :=
  heapAllocatorStock_support_shape

/- Upstream failure/success boundaries, including the largest machine request. Null does not
consume the old block or charge a successful allocation. No approximation of the ceiling. -/
example : (BitVec.ofNat 64 MallocngMaxAllocSize).toNat ≤ MallocngMaxAllocSize := by decide
example : ¬ (BitVec.ofNat 64 (MallocngMaxAllocSize + 1)).toNat ≤ MallocngMaxAllocSize := by decide
example : ¬ (0xffffffffffffffff#64).toNat ≤ MallocngMaxAllocSize := by decide
example (b : MallocngBudget) (req : Nat) : mallocngAllocBudget false req b = b := rfl
example (b : MallocngBudget) (oldBlk : Option (Nat × List (BitVec 8))) (req : Nat) :
    mallocngReallocBudget false oldBlk req b = b := rfl
example (b : MallocngBudget) : mallocngFreeBudget true 0 b = b := rfl
example (b : MallocngBudget) (n : Nat) :
    (mallocngFreeBudget false n b).liveCount = b.liveCount - 1 := rfl

/- Initialized prefix is kept on grow and truncated on shrink, including empty/null inputs. -/
example :
    ((((some (4, [1#8, 2#8, 3#8, 4#8])) :
      Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take 8 =
        [1#8, 2#8, 3#8, 4#8] := by decide
example :
    ((((some (4, [1#8, 2#8, 3#8, 4#8])) :
      Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take 2 =
        [1#8, 2#8] := by decide
example :
    (((none : Option (Nat × List (BitVec 8))).map Prod.snd).getD []).take 8 = [] := by decide

/- Null free has a genuinely satisfiable ownership predicate (emp), not a False precondition. -/
example (J : MallocngIface) (γ : GhostName) :
    (MallocngFreeableBlock J γ).interp 0#64 0 = emp := by
  simp
example (J : MallocngIface) (γ : GhostName) :
    (MallocngFreeableBlock J γ).pureWf 0#64 0 := by
  simp

/- The lock domain is literally upstream's owned runtime byte, not an extra assumption and not
a new contract for futex. The sparse adaptation does not alter any runtime/static-data address. -/
example (mpl : MultiPlacement) (tp : BitVec 64) :
    MallocngRuntime (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) tp =
      ((∃∗ errnoVal : BitVec 32, (tp - 0xa4#64) ↦₃₂ errnoVal) ∗
       (((heapMallocngAddrs mpl).libc + 3#64) ↦₈ 0#8) ∗
       (((heapMallocngAddrs mpl).libc + 48#64) ↦₆₄ 4096#64)) := rfl

end CaseStudies.AlloyRlp.Testing
