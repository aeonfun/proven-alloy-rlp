module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTight
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableTight
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableMalloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableRecheck
import all CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs AllocatorEntry

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- The existing carried allocator proof also works at Tier B placements
under every supervisor satisfying the proved allocator syscall conditions. -/
theorem tierB_malloc_tight_svc {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl)
    (svc : State → State) (hv : AppendWritableSvcValid svc) (γ : GhostName)
    (P : Program) (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = svc) :
    subroutine_ok P (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (mallocngMallocTightSpec J svc γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 44))) := by
  let view := heapAllocatorSparsePlacement mpl
  have hentry := appendWritable_carried_malloc_tight view svc
    (heapAllocatorCarried_placeable hp) hv γ
  unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk at hentry
  obtain ⟨_, i, off, hi, hc⟩ := hentry
  change lookupBlockSym "malloc" heapAllocatorCarried.blocks = some (i, off) at hi
  have hlook : lookupBlockSym "malloc" heapAllocatorCarried.blocks = some (4, 0) := by decide
  rw [hlook] at hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl, rfl⟩
  have haddr : heapAllocatorCarried.fnAddr view "malloc" = mpl.base 44 := by
    simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]
    exact heapAllocator_sparse_base mpl 4 44 (by decide)
  have hprog : AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg view 4 svc =
      (heapAllocatorCarried.blockProgram view 4).withSvc svc := rfl
  rw [hprog, haddr] at hc
  have hc' : subroutine_ok ((heapAllocatorCarried.blockProgram view 4).withSvc svc) (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (mallocngMallocTightSpec J svc γ (mallocngAddrsOfPlacement view) (mpl.base 44))) := by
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
  have hload : ((heapAllocatorCarried.blockProgram view 4).withSvc svc).CodeLoaded s0.mem :=
    (hcarried 4 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, he, ho⟩ := subroutine_ok_elim_steps_outcome hc' x R s0 hpc hrun hpre hsp hload
  refine ⟨sf, Steps.of_sameHooks ?_ ?_ he, ho⟩
  · intro pc
    rw [hn, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  · simpa only [Program.withSvc_svc] using hs.symm

/-- Tight realloc at the Tier B entry under the same proved supervisor.
The terminal predicate uses the original request; normal accounting is unchanged. -/
theorem tierB_realloc_tight_svc {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl)
    (svc : State → State) (hv : AppendWritableSvcValid svc) (γ : GhostName)
    (P : Program) (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = svc) :
    subroutine_ok P (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (mallocngReallocTightSpec J svc γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 52))) := by
  let view := heapAllocatorSparsePlacement mpl
  have hentry := appendWritable_carried_realloc_tight view svc
    (heapAllocatorCarried_placeable hp) hv γ
  unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk at hentry
  obtain ⟨_, i, off, hi, hc⟩ := hentry
  change lookupBlockSym "realloc" heapAllocatorCarried.blocks = some (i, off) at hi
  have hlook : lookupBlockSym "realloc" heapAllocatorCarried.blocks = some (13, 0) := by decide
  rw [hlook] at hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl, rfl⟩
  have haddr : heapAllocatorCarried.fnAddr view "realloc" = mpl.base 52 := by
    simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]
    exact heapAllocator_sparse_base mpl 13 52 (by decide)
  have hprog : AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg view 13 svc =
      (heapAllocatorCarried.blockProgram view 13).withSvc svc := rfl
  rw [hprog, haddr] at hc
  have hc' : subroutine_ok ((heapAllocatorCarried.blockProgram view 13).withSvc svc) (mpl.base 52)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (mallocngReallocTightSpec J svc γ (mallocngAddrsOfPlacement view) (mpl.base 52))) := by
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
  have hload : ((heapAllocatorCarried.blockProgram view 13).withSvc svc).CodeLoaded s0.mem :=
    (hcarried 13 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, he, ho⟩ := subroutine_ok_elim_steps_outcome hc' x R s0 hpc hrun hpre hsp hload
  refine ⟨sf, Steps.of_sameHooks ?_ ?_ he, ho⟩
  · intro pc
    rw [hn, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  · simpa only [Program.withSvc_svc] using hs.symm

end CaseStudies.AlloyRlp.Proofs
