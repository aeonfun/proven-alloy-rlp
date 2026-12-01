module

public import CaseStudies.AlloyRlp.Proofs.TierBVectorOom
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableMalloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableMalloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableRecheck
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced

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
      (CaseStudies.AlloyRlp.Proofs.AppendWritableRecheck.ensure
        `VerifiedLibraries.Mallocng.Proofs.freePlaced_entry_ok).run {source, done}
    logInfo m!"Kernel rechecked vector cleanup root {target}; {st.done.size} carried declarations"

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs AllocatorEntry
local notation "CJ" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- Closed free for the carried allocator and the proved dispatcher. -/
theorem appendWritable_carried_free (mpl : MultiPlacement) (svc : State → State)
    (hp : heapAllocatorCarried.Placeable mpl) (hv : AppendWritableSvcValid svc) (γ : GhostName) :
    AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk mpl svc "free"
      (allocatorFreeSpec CJ γ (mallocngAddrsOfPlacement mpl)) :=
  AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.freePlaced_entry_ok
    AppendWritableRechecked.VerifiedLibraries.Mallocng.Proofs.placed_nontrivialFree_ok
    mpl svc hp hv γ

theorem tierB_free_svc {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl)
    (svc : State → State) (hv : AppendWritableSvcValid svc) (γ : GhostName)
    (P : Program) (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = svc) :
    subroutine_ok P (mpl.base 43)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec CJ γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 43))) := by
  let view := heapAllocatorSparsePlacement mpl
  have hentry := appendWritable_carried_free view svc
    (heapAllocatorCarried_placeable hp) hv γ
  unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk at hentry
  obtain ⟨_, i, off, hi, hc⟩ := hentry
  change lookupBlockSym "free" heapAllocatorCarried.blocks = some (i, off) at hi
  have hlook : lookupBlockSym "free" heapAllocatorCarried.blocks = some (3, 0) := by decide
  rw [hlook] at hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl, rfl⟩
  have haddr : heapAllocatorCarried.fnAddr view "free" = mpl.base 43 := by
    simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]
    exact heapAllocator_sparse_base mpl 3 43 (by decide)
  have hprog : AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg view 3 svc =
      (heapAllocatorCarried.blockProgram view 3).withSvc svc := rfl
  rw [hprog, haddr] at hc
  have hc' : subroutine_ok ((heapAllocatorCarried.blockProgram view 3).withSvc svc) (mpl.base 43)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec CJ γ (mallocngAddrsOfPlacement view) (mpl.base 43))) := by
    refine subroutine_ok_mono hc ?_ (fun _ _ _ _ hq => hq)
    intro x R s0 hm
    change s0.mem ⊨ (_ ∗ ⌜alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hm
    change s0.mem ⊨ (_ ∗ ⌜heapAllocatorCarried.CodeLoaded view s0.mem⌝) ∗ R
    have rotate (A B : SepProp) : (A ∗ B) ∗ R = (A ∗ R) ∗ B := by ac_rfl
    rw [rotate, satisfies_sepConj_pure] at hm ⊢
    exact ⟨hm.1, carriedLoaded_of_stockLoaded hp (heapStockLoaded_of_extracted hm.2)⟩
  refine subroutine_ok_of_steps_outcome ?_
  intro x R s0 hpc hrun hpre hsp _
  have hcl : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem := by
    have hm := hpre
    change s0.mem ⊨ (_ ∗ ⌜alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hm
    rw [sepConj_right_comm, satisfies_sepConj_pure] at hm
    exact hm.2
  have hcarried := carriedLoaded_of_stockLoaded hp (heapStockLoaded_of_extracted hcl)
  have hload : ((heapAllocatorCarried.blockProgram view 3).withSvc svc).CodeLoaded s0.mem :=
    (hcarried 3 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, he, ho⟩ := subroutine_ok_elim_steps_outcome hc' x R s0 hpc hrun hpre hsp hload
  refine ⟨sf, Steps.of_sameHooks ?_ ?_ he, ho⟩
  · intro pc
    rw [hn, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  · simpa only [Program.withSvc_svc] using hs.symm

/-- The existing vector cleanup call uses the proved allocator, with no
new caller premise and no terminal OOM outcome. -/
theorem tierBVector_free_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : TierBProvedAllocator J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = appendWritableSvc) :
    subroutine_ok P (mpl.base 43)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorFreeSpec J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 43))) := by
  rcases hAlloc with ⟨hp, rfl⟩
  exact tierB_free_svc hp appendWritableSvc appendWritableSvc_valid γ P hno hsvc

end CaseStudies.AlloyRlp.Proofs
