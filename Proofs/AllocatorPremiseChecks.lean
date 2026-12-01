module

public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorEntryFree
public import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.PremiseChecks
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open Proofs Proofs.AllocatorEntry


/-- Literal expansion of the historical countermodel for Spec-pure sanity statements. -/
macro "freeOutOfRangePlacement%" : term =>
  `(({
    base i := if i = 46 then BitVec.ofNat 64 (0x10000 + 4096 * 43 + 0x10000000)
      else BitVec.ofNat 64 (0x10000 + 4096 * i)
    ρ s :=
      if s = "__malloc_size_classes" then 0x1000000#64
      else if s = "debruijn32.4681 [musl_heap]" then 0x1001000#64
      else if s = "med_cnt_tab [musl_heap]" then 0x1002000#64
      else if s = "small_cnt_tab [musl_heap]" then 0x1003000#64
      else if s = "debruijn32.5048 [musl_heap]" then 0x1004000#64
      else if s = "__malloc_context" then 0x1005000#64
      else if s = "__malloc_lock" then 0x1006000#64
      else if s = "__malloc_replaced" then 0x1007000#64
      else if s = "__aligned_alloc_replaced" then 0x1008000#64
      else if s = "__libc" then 0x1009000#64
      else 0#64
    } : Arm64.Obj.MultiPlacement))

theorem countermodel_literal_eq : freeOutOfRangePlacement% =
    Proofs.AllocatorEntry.freeOutOfRangePlacement := rfl

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

/-- A concrete placement with separated code and named data for the Heap library. -/
def allocatorHeapValidPlacement : MultiPlacement where
  base i := BitVec.ofNat 64 (0x100000 + i * 0x10000)
  ρ s := BitVec.ofNat 64
    (0x1000000 + (alloyRlpHeapMultiLib.data.map (·.sym)).idxOf s * 0x10000)

/-- The allocator premise's Heap guard has a kernel-checked witness. -/
theorem allocatorHeapValidPlacement_placeable :
    alloyRlpHeapMultiLib.Placeable allocatorHeapValidPlacement :=
  MultiPlacedLib.placeable_of_checkPlaceable (by decide +kernel)

/-- The Heap guard is inhabited independently of any allocator assumption. -/
theorem allocatorHeapGuard_nonempty : ∃ mpl, alloyRlpHeapMultiLib.Placeable mpl :=
  ⟨allocatorHeapValidPlacement, allocatorHeapValidPlacement_placeable⟩

/-- A corresponding concrete placement for the distinct Tier C Heap library. -/
def allocatorTierCValidPlacement : MultiPlacement where
  base i := BitVec.ofNat 64 (0x100000 + i * 0x10000)
  ρ s := BitVec.ofNat 64
    (0x1000000 + (alloyRlpTierCHeapMultiLib.data.map (·.sym)).idxOf s * 0x10000)

/-- Every Tier C heap theorem's placement domain is inhabited. -/
theorem allocatorTierCValidPlacement_placeable :
    alloyRlpTierCHeapMultiLib.Placeable allocatorTierCValidPlacement :=
  MultiPlacedLib.placeable_of_checkPlaceable (by decide +kernel)

/-- The Tier C guard is inhabited independently of any allocator assumption. -/
theorem allocatorTierCGuard_nonempty : ∃ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl :=
  ⟨allocatorTierCValidPlacement, allocatorTierCValidPlacement_placeable⟩

/-- The old free trampoline countermodel violates the Heap guard's branch range. -/
theorem allocatorHeapGuard_excludes_countermodel :
    ¬ alloyRlpHeapMultiLib.Placeable freeOutOfRangePlacement := by
  intro hp
  have h := (hp.blocks_ok 43 (by decide)).relocs_ok
    { off := 0, kind := .jump26, sym := "__libc_free" } (by decide)
  have hbad := h.2.2
  change BranchInRange 0x3b000#64 0x1003b000#64 at hbad
  exact freeOutOfRange_not_in_range hbad

/-- The same malformed placement also fails the Tier C guard. -/
theorem allocatorTierCGuard_excludes_countermodel :
    ¬ alloyRlpTierCHeapMultiLib.Placeable freeOutOfRangePlacement := by
  intro hp
  have h := (hp.blocks_ok 46 (by decide)).relocs_ok
    { off := 88, kind := .call26, sym := "__rustc::__rust_realloc" } (by decide)
  have hbad := h.2.2
  change BranchInRange 0x1003b058#64 0x15000#64 at hbad
  exact (by unfold BranchInRange; decide : ¬ BranchInRange 0x1003b058#64 0x15000#64) hbad

/-- The complete free clause at every Heap-guarded placement needs no allocator premise. -/
theorem allocatorHeapGuard_free_ok {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 3)
      ((heapAllocatorSparsePlacement mpl).base 3)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 3))) := by
  simpa only [Proofs.allocatorInterface_upstream] using allocatorFree_ok_of_placeable hp γ

/-- The complete free clause of the append adapter at every valid Tier C placement. -/
theorem allocatorTierCAppendGuard_free_ok {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) 3)
      ((heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base 3)
      (withStockCL (appendAllocatorHeapPlacement mpl) heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl))))
          ((heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)).base 3))) := by
  simpa only [Proofs.allocatorInterface_upstream] using
    allocatorFree_ok_of_carried_placeable (appendAllocator_carried_placeable hp) γ

/-- The complete free clause of the raw adapter at every valid Tier C placement. -/
theorem allocatorTierCRawGuard_free_ok {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)) 3)
      ((heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)).base 3)
      (withStockCL (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl) heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl))))
          ((heapAllocatorSparsePlacement (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl)).base 3))) := by
  have h := stock_entry_of_agreement (p := appendAllocatorHeapPlacement mpl)
    (q := Raw.rawAllocatorHeapPlacement mpl) (i := 3) (by decide)
    (raw_append_stock_base mpl) (raw_append_stock_code mpl)
    (allocatorTierCAppendGuard_free_ok hp γ)
  have ha : mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) =
      mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (Raw.rawAllocatorHeapPlacement mpl)) :=
    (appendAllocator_sparse_addrs mpl).trans (Raw.raw_allocator_addrs mpl).symm
  rw [ha, raw_append_stock_base mpl 3 (by decide)] at h
  exact h

/-- The complete free clause of the words adapter at every valid Tier C placement. -/
theorem allocatorTierCWordsGuard_free_ok {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) (γ : GhostName) :
    subroutine_ok (mallocngLib.blockProgram (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) 3)
      ((heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)).base 3)
      (withStockCL (tierCAllocatorPlacement mpl) heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl))))
          ((heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)).base 3))) := by
  have h := stock_entry_of_agreement (p := appendAllocatorHeapPlacement mpl)
    (q := tierCAllocatorPlacement mpl) (i := 3) (by decide)
    (tierC_append_stock_base mpl) (tierC_append_stock_code mpl)
    (allocatorTierCAppendGuard_free_ok hp γ)
  have ha : mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) =
      mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) :=
    (appendAllocator_sparse_addrs mpl).trans (tierCAllocator_addrs mpl).symm
  rw [ha, tierC_append_stock_base mpl 3 (by decide)] at h
  exact h

/-- No valid Tier C placement maps to the old countermodel through the append adapter. -/
theorem allocatorTierCAppendGuard_excludes_countermodel_image {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    appendAllocatorHeapPlacement mpl ≠ freeOutOfRangePlacement := by
  intro heq
  have h := (hp.blocks_ok 21 (by decide)).relocs_ok
    { off := 0, kind := .jump26, sym := "__libc_free" } (by decide)
  have hbranch := h.2.2
  have hn : alloyRlpTierCHeapMultiLib.blocks[21].b2bNext?
      { off := 0, kind := .jump26, sym := "__libc_free" } = none := by decide
  simp only [CodeBlock.relocTarget, hn, ite_self] at hbranch
  change BranchInRange (mpl.base 21 + 0#64) (mpl.base 24 + 0#64) at hbranch
  simp only [BitVec.add_zero] at hbranch
  have hb3 := congrArg (fun p => (heapAllocatorSparsePlacement p).base 3) heq
  have hb6 := congrArg (fun p => (heapAllocatorSparsePlacement p).base 6) heq
  change mpl.base 21 = 0x3b000#64 at hb3
  change mpl.base 24 = 0x1003b000#64 at hb6
  rw [hb3, hb6] at hbranch
  exact freeOutOfRange_not_in_range hbranch

/-- No valid Tier C placement maps to the old countermodel through the raw adapter. -/
theorem allocatorTierCRawGuard_excludes_countermodel_image {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl ≠ freeOutOfRangePlacement := by
  intro heq
  have h := (hp.blocks_ok 21 (by decide)).relocs_ok
    { off := 0, kind := .jump26, sym := "__libc_free" } (by decide)
  have hbranch := h.2.2
  have hn : alloyRlpTierCHeapMultiLib.blocks[21].b2bNext?
      { off := 0, kind := .jump26, sym := "__libc_free" } = none := by decide
  simp only [CodeBlock.relocTarget, hn, ite_self] at hbranch
  change BranchInRange (mpl.base 21 + 0#64) (mpl.base 24 + 0#64) at hbranch
  simp only [BitVec.add_zero] at hbranch
  have hb3 := congrArg (fun p => (heapAllocatorSparsePlacement p).base 3) heq
  have hb6 := congrArg (fun p => (heapAllocatorSparsePlacement p).base 6) heq
  change mpl.base 21 = 0x3b000#64 at hb3
  change mpl.base 24 = 0x1003b000#64 at hb6
  rw [hb3, hb6] at hbranch
  exact freeOutOfRange_not_in_range hbranch

/-- No valid Tier C placement maps to the old countermodel through the words adapter. -/
theorem allocatorTierCWordsGuard_excludes_countermodel_image {mpl : MultiPlacement}
    (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) :
    tierCAllocatorPlacement mpl ≠ freeOutOfRangePlacement := by
  intro heq
  have h := (hp.blocks_ok 21 (by decide)).relocs_ok
    { off := 0, kind := .jump26, sym := "__libc_free" } (by decide)
  have hbranch := h.2.2
  have hn : alloyRlpTierCHeapMultiLib.blocks[21].b2bNext?
      { off := 0, kind := .jump26, sym := "__libc_free" } = none := by decide
  simp only [CodeBlock.relocTarget, hn, ite_self] at hbranch
  change BranchInRange (mpl.base 21 + 0#64) (mpl.base 24 + 0#64) at hbranch
  simp only [BitVec.add_zero] at hbranch
  have hb3 := congrArg (fun p => (heapAllocatorSparsePlacement p).base 3) heq
  have hb6 := congrArg (fun p => (heapAllocatorSparsePlacement p).base 6) heq
  change mpl.base 21 = 0x3b000#64 at hb3
  change mpl.base 24 = 0x1003b000#64 at hb6
  rw [hb3, hb6] at hbranch
  exact freeOutOfRange_not_in_range hbranch

end CaseStudies.AlloyRlp.Proofs.PremiseChecks
