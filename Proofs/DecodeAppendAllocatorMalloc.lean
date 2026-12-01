module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorRecheck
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
    let portPrefix := `CaseStudies.AlloyRlp.Proofs.AppendRechecked
    for (n, _) in env.constants.toList do
      if portPrefix.isPrefixOf n then
        done := done.insert (n.replacePrefix portPrefix .anonymous) n
    let (target, st) ←
      (do
        let _ ← CaseStudies.AlloyRlp.Proofs.AppendRecheck.ensure
          `VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tight_uncond_ok
        CaseStudies.AlloyRlp.Proofs.AppendRecheck.ensure
          `VerifiedLibraries.Mallocng.Proofs.mallocPlaced_entry_tight_ok_of_impl).run {source, done}
    logInfo m!"Kernel rechecked malloc root {target}; {st.done.size} total carried declarations"

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Tight malloc for the carried real allocator image, with all internal
callees supplied by their kernel-checked machine-code proofs. -/
theorem append_carried_malloc_tight (mpl : MultiPlacement) (svc : State → State)
    (hPlace : heapAllocatorCarried.Placeable mpl)
    (hSvc : MallocngSvcValid svc) (γ : GhostName) :
    AppendRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk mpl svc "malloc"
      (mallocngMallocTightSpec mallocngIface svc γ (mallocngAddrsOfPlacement mpl)) :=
  AppendRechecked.VerifiedLibraries.Mallocng.Proofs.mallocPlaced_entry_tight_ok_of_impl
    (AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_libcMallocImpl_tight_uncond_ok
      AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok
      (AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocSlot_full_ok
        AppendRechecked.VerifiedLibraries.Mallocng.Proofs.placed_allocMeta_full_ok))
    mpl svc hPlace hSvc γ

end CaseStudies.AlloyRlp.Proofs
