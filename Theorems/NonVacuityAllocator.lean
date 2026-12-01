module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.NonVacuityAllocator

/-! Concrete non-vacuity certificates. Local `let` bindings spell out the
witnesses without introducing new specification constants. The corresponding
construction proofs live in Proofs; each alias is checked against this full
statement by Lean and by the unchanged strict statement-closure audit. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

theorem allocatorHeapGuard_free_ok_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    let view : MultiPlacement → MultiPlacement := fun mpl => Proofs.heapAllocatorSparsePlacement mpl;
    let program : MultiPlacement → Program := fun mpl => mallocngLib.blockProgram (view mpl) 3;
    let spec :
      MultiPlacement →
        GhostName →
          Spec
            (BitVec 64 ×
              BitVec 64 × Nat × BitVec 64 × BitVec 64 × MallocngBudget × List (BitVec 64 × Nat)) :=
      fun mpl γ =>
      Proofs.withStockCL mpl Proofs.heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ (mallocngAddrsOfPlacement (view mpl)))
          ((view mpl).base 3));
    let args :
      BitVec 64 × BitVec 64 × Nat × BitVec 64 × BitVec 64 × MallocngBudget × List (BitVec 64 × Nat) :=
      (0#64, 0x2000000#64, 0, 0x30000a4#64, 0x6000000#64, mallocngZeroBudget, []);
    alloyRlpHeapMultiLib.Placeable placement ∧
      ∃ γ s sf,
        AapcsEntry s ((view placement).base 3) ∧
          (program placement).CodeLoaded s.mem ∧
            s.mem ⊨ (spec placement γ).pre args s ∧
              Steps (program placement) s sf ∧ SubroutineOutcome (spec placement γ) args emp s sf
    := CaseStudies.AlloyRlp.Witnesses.allocatorHeapGuard_free_ok_nonvacuous

theorem allocatorTierCRawGuard_free_ok_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    let view : MultiPlacement → MultiPlacement := fun mpl => Proofs.heapAllocatorSparsePlacement mpl;
    let program : MultiPlacement → Program := fun mpl => mallocngLib.blockProgram (view mpl) 3;
    let spec :
      MultiPlacement →
        GhostName →
          Spec
            (BitVec 64 ×
              BitVec 64 × Nat × BitVec 64 × BitVec 64 × MallocngBudget × List (BitVec 64 × Nat)) :=
      fun mpl γ =>
      Proofs.withStockCL mpl Proofs.heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ (mallocngAddrsOfPlacement (view mpl)))
          ((view mpl).base 3));
    let args :
      BitVec 64 × BitVec 64 × Nat × BitVec 64 × BitVec 64 × MallocngBudget × List (BitVec 64 × Nat) :=
      (0#64, 0x2000000#64, 0, 0x30000a4#64, 0x6000000#64, mallocngZeroBudget, []);
    alloyRlpTierCHeapMultiLib.Placeable placement ∧
      ∃ γ s sf,
        AapcsEntry s ((view (rawAllocatorHeapPlacement placement)).base 3) ∧
          (program (rawAllocatorHeapPlacement placement)).CodeLoaded s.mem ∧
            s.mem ⊨ (spec (rawAllocatorHeapPlacement placement) γ).pre args s ∧
              Steps (program (rawAllocatorHeapPlacement placement)) s sf ∧
                SubroutineOutcome (spec (rawAllocatorHeapPlacement placement) γ) args emp s sf
    := CaseStudies.AlloyRlp.Witnesses.allocatorTierCRawGuard_free_ok_nonvacuous

theorem allocatorContract_of_placeable_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 + List.idxOf s (List.map (fun x => x.sym) alloyRlpHeapMultiLib.data) * 65536) };
    alloyRlpHeapMultiLib.Placeable placement ∧ AllocatorContract mallocngIface placement
    := CaseStudies.AlloyRlp.Witnesses.allocatorContract_of_placeable_nonvacuous

theorem allocatorContract_of_tierC_placeable_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    alloyRlpTierCHeapMultiLib.Placeable placement ∧
      AllocatorContract mallocngIface (rawAllocatorHeapPlacement placement)
    := CaseStudies.AlloyRlp.Witnesses.allocatorContract_of_tierC_placeable_nonvacuous

theorem allocatorHeapGuard_nonempty_nonvacuous :
    ∃ mpl, alloyRlpHeapMultiLib.Placeable mpl
    := CaseStudies.AlloyRlp.Witnesses.allocatorHeapGuard_nonempty_nonvacuous

theorem allocatorTierCGuard_nonempty_nonvacuous :
    ∃ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl
    := CaseStudies.AlloyRlp.Witnesses.allocatorTierCGuard_nonempty_nonvacuous

theorem allocatorHeapGuard_excludes_countermodel_nonvacuous :
    (∃ mpl, alloyRlpHeapMultiLib.Placeable mpl) ∧
      ¬alloyRlpHeapMultiLib.Placeable
          {
            base := fun i =>
              if i = 46 then BitVec.ofNat 64 (65536 + 4096 * 43 + 268435456)
              else BitVec.ofNat 64 (65536 + 4096 * i),
            ρ := fun s =>
              if s = "__malloc_size_classes" then 0x1000000#64
              else
                if s = "debruijn32.4681 [musl_heap]" then 16781312#64
                else
                  if s = "med_cnt_tab [musl_heap]" then 16785408#64
                  else
                    if s = "small_cnt_tab [musl_heap]" then 16789504#64
                    else
                      if s = "debruijn32.5048 [musl_heap]" then 16793600#64
                      else
                        if s = "__malloc_context" then 16797696#64
                        else
                          if s = "__malloc_lock" then 16801792#64
                          else
                            if s = "__malloc_replaced" then 16805888#64
                            else
                              if s = "__aligned_alloc_replaced" then 16809984#64
                              else if s = "__libc" then 16814080#64 else 0#64 }
    := CaseStudies.AlloyRlp.Witnesses.allocatorHeapGuard_excludes_countermodel_nonvacuous

theorem allocatorTierCGuard_excludes_countermodel_nonvacuous :
    (∃ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl) ∧
      ¬alloyRlpTierCHeapMultiLib.Placeable
          {
            base := fun i =>
              if i = 46 then BitVec.ofNat 64 (65536 + 4096 * 43 + 268435456)
              else BitVec.ofNat 64 (65536 + 4096 * i),
            ρ := fun s =>
              if s = "__malloc_size_classes" then 0x1000000#64
              else
                if s = "debruijn32.4681 [musl_heap]" then 16781312#64
                else
                  if s = "med_cnt_tab [musl_heap]" then 16785408#64
                  else
                    if s = "small_cnt_tab [musl_heap]" then 16789504#64
                    else
                      if s = "debruijn32.5048 [musl_heap]" then 16793600#64
                      else
                        if s = "__malloc_context" then 16797696#64
                        else
                          if s = "__malloc_lock" then 16801792#64
                          else
                            if s = "__malloc_replaced" then 16805888#64
                            else
                              if s = "__aligned_alloc_replaced" then 16809984#64
                              else if s = "__libc" then 16814080#64 else 0#64 }
    := CaseStudies.AlloyRlp.Witnesses.allocatorTierCGuard_excludes_countermodel_nonvacuous

theorem allocatorTierCRawGuard_excludes_countermodel_image_nonvacuous :
    let placement : MultiPlacement :=
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64
            (16777216 +
              List.idxOf s (List.map (fun x => x.sym) alloyRlpTierCHeapMultiLib.data) * 65536) };
    alloyRlpTierCHeapMultiLib.Placeable placement ∧
      rawAllocatorHeapPlacement placement ≠
        {
          base := fun i =>
            if i = 46 then BitVec.ofNat 64 (65536 + 4096 * 43 + 268435456)
            else BitVec.ofNat 64 (65536 + 4096 * i),
          ρ := fun s =>
            if s = "__malloc_size_classes" then 0x1000000#64
            else
              if s = "debruijn32.4681 [musl_heap]" then 16781312#64
              else
                if s = "med_cnt_tab [musl_heap]" then 16785408#64
                else
                  if s = "small_cnt_tab [musl_heap]" then 16789504#64
                  else
                    if s = "debruijn32.5048 [musl_heap]" then 16793600#64
                    else
                      if s = "__malloc_context" then 16797696#64
                      else
                        if s = "__malloc_lock" then 16801792#64
                        else
                          if s = "__malloc_replaced" then 16805888#64
                          else
                            if s = "__aligned_alloc_replaced" then 16809984#64
                            else if s = "__libc" then 16814080#64 else 0#64 }
    := CaseStudies.AlloyRlp.Witnesses.allocatorTierCRawGuard_excludes_countermodel_image_nonvacuous

end CaseStudies.AlloyRlp
