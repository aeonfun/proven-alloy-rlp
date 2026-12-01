module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableRecheck
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocEntryProof

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000

open Lean Meta Elab Command in
run_cmd do
  let source ← liftIO <| importModules #[{module := `VerifiedLibraries.Mallocng.Proofs.Top}]
    (← getOptions) (trustLevel := 0) (leakEnv := true)
  liftTermElabM do
    let env ← getEnv
    let mut done : Std.HashMap Name Name := {}
    let portPrefix := `CaseStudies.AlloyRlp.Proofs.AppendWritableRechecked
    for (n, _) in env.constants.toList do
      if portPrefix.isPrefixOf n then
        done := done.insert (n.replacePrefix portPrefix .anonymous) n
    let (target, st) ←
      (do
        let _ ← CaseStudies.AlloyRlp.Proofs.AppendWritableRecheck.ensure
          `VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tight_uncond_ok
        CaseStudies.AlloyRlp.Proofs.AppendWritableRecheck.ensure
          `VerifiedLibraries.Mallocng.Proofs.mallocPlaced_entry_tight_ok_of_impl).run {source, done}
    logInfo m!"Kernel rechecked malloc root {target}; {st.done.size} total carried declarations"

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Tight malloc for the carried real allocator image, with all internal
callees supplied by their kernel-checked machine-code proofs. -/
theorem appendWritable_carried_malloc_tight (mpl : MultiPlacement) (svc : State → State)
    (hPlace : heapAllocatorCarried.Placeable mpl)
    (hSvc : AppendWritableSvcValid svc) (γ : GhostName) :
    AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk mpl svc "malloc"
      (mallocngMallocTightSpec mallocngIface svc γ (mallocngAddrsOfPlacement mpl)) :=
  AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.mallocPlaced_entry_tight_ok_of_impl
    (AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tight_uncond_ok
      AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok
      (AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocSlot_full_ok
        AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok))
    mpl svc hPlace hSvc γ

/-- Closed tight realloc certificate for the carried actual allocator image.
All internal allocator callees are supplied by their kernel-rechecked proofs. -/
theorem appendWritable_carried_realloc_tight (mpl : Arm64.Obj.MultiPlacement) (svc : Arm64.State → Arm64.State)
    (hPlace : heapAllocatorCarried.Placeable mpl)
    (hSvc : AppendWritableSvcValid svc) (γ : Arm64.GhostName) :
    AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk mpl svc "realloc"
      (VerifiedLibraries.Mallocng.Proofs.mallocngReallocTightSpec
        VerifiedLibraries.Mallocng.Proofs.mallocngIface svc γ
        (VerifiedLibraries.Mallocng.mallocngAddrsOfPlacement mpl)) :=
  AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.reallocPlaced_entry_tight_ok
    (AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tightK_uncond_ok
      AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok
      (AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocSlot_full_ok
        AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok))
    (AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_libcFree_ok
      AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_nontrivialFree_ok)
    mpl svc hPlace hSvc γ

end CaseStudies.AlloyRlp.Proofs
