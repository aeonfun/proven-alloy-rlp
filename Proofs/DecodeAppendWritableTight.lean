module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSymbols
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableMalloc
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableMalloc
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorCarried
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableRecheck
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorExecution
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Transfer the carried loading conjunct from the actual Tier C image. -/
private theorem appendAllocator_withCarriedCL {α : Type} {prog : Program} {entry : BitVec 64}
    {mpl : MultiPlacement} (hp : alloyRlpTierCHeapMultiLib.Placeable mpl) {spec : Spec α}
    (h : subroutine_ok prog entry
      (heapAllocatorCarried.withCodeLoaded
        (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) spec)) :
    subroutine_ok prog entry (alloyRlpTierCHeapMultiLib.withCodeLoaded mpl spec) := by
  refine subroutine_ok_mono h ?_ (fun _ _ _ _ hp => hp)
  intro x R s0 hm
  change s0.mem ⊨ (spec.pre x s0 ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded mpl s0.mem⌝) ∗ R at hm
  change s0.mem ⊨ (spec.pre x s0 ∗
    ⌜heapAllocatorCarried.CodeLoaded
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)) s0.mem⌝) ∗ R
  have rotate (P Q : SepProp) : (P ∗ Q) ∗ R = (P ∗ R) ∗ Q := by ac_rfl
  rw [rotate, satisfies_sepConj_pure] at hm ⊢
  exact ⟨hm.1, appendAllocator_carried_loaded hp hm.2⟩

/-- Closed tight realloc at the real Tier C entry, for any valid allocator
supervisor and any hook-free caller using that supervisor. All allocator
callees are proved over the actual carried machine code. -/
theorem appendWritable_realloc_tight [RlpTierCHeapPlaced]
    (svc : State → State) (hSvc : AppendWritableSvcValid svc) (γ : GhostName)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = svc) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok P (tchMpl.base 30)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (mallocngReallocTightSpec mallocngIface svc γ A) (tchMpl.base 30))) := by
  dsimp only
  let view := heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)
  have hp := appendAllocator_carried_placeable RlpTierCHeapPlaced.placeable
  have hentry := appendWritable_carried_realloc_tight view svc hp hSvc γ
  unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk at hentry
  obtain ⟨_, i, off, hi, hc⟩ := hentry
  change lookupBlockSym "realloc" heapAllocatorCarried.blocks = some (i, off) at hi
  have hlook : lookupBlockSym "realloc" heapAllocatorCarried.blocks = some (13, 0) := by decide
  rw [hlook] at hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl, rfl⟩
  have haddr : heapAllocatorCarried.fnAddr view "realloc" = tchMpl.base 30 := by
    rw [heapCarried_fnAddr_realloc]
    rfl
  have hbase : view.base 13 = tchMpl.base 30 := rfl
  have hprog : AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg view 13 svc =
      (heapAllocatorCarried.blockProgram view 13).withSvc svc := by
    unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg
    rfl
  rw [hprog, haddr, hbase] at hc
  have hc' := appendAllocator_withCarriedCL RlpTierCHeapPlaced.placeable hc
  refine subroutine_ok_of_steps_outcome ?_
  intro x R s0 hpc hrun hpre hsp _
  have hm : s0.mem ⊨
      ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
      ((ToBaseSpec.toSpec (mallocngReallocTightSpec mallocngIface svc γ
        (mallocngAddrsOfPlacement view)) (tchMpl.base 30)).pre x s0 ∗ R) := by
    have heq :
        (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (ToBaseSpec.toSpec (mallocngReallocTightSpec mallocngIface svc γ
            (mallocngAddrsOfPlacement view)) (tchMpl.base 30))).pre x s0 ∗ R =
        ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
          ((ToBaseSpec.toSpec (mallocngReallocTightSpec mallocngIface svc γ
            (mallocngAddrsOfPlacement view)) (tchMpl.base 30)).pre x s0 ∗ R) := by
      dsimp only [MultiPlacedLib.withCodeLoaded]
      ac_rfl
    exact heq ▸ hpre
  rw [satisfies_pure_sepConj] at hm
  have hcl : ((heapAllocatorCarried.blockProgram view 13).withSvc svc).CodeLoaded s0.mem :=
    (appendAllocator_carried_loaded RlpTierCHeapPlaced.placeable hm.1 13 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hc' x R s0 hpc hrun hpre hsp hcl
  refine ⟨sf, Steps.of_sameHooks ?_ ?_ hs, hout⟩
  · intro pc
    rw [hno, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  · simpa only [Program.withSvc_svc] using hsvc.symm

/-- Tight malloc at the actual Tier C entry and caller dispatcher. -/
theorem appendWritable_malloc_tight [RlpTierCHeapPlaced]
    (svc : State → State) (hSvc : AppendWritableSvcValid svc) (γ : GhostName)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = svc) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok P (tchMpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (mallocngMallocTightSpec mallocngIface svc γ A) (tchMpl.base 22))) := by
  dsimp only
  let view := heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)
  have hp := appendAllocator_carried_placeable RlpTierCHeapPlaced.placeable
  have hentry := appendWritable_carried_malloc_tight view svc hp hSvc γ
  unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngMultiEntryOk at hentry
  obtain ⟨_, i, off, hi, hc⟩ := hentry
  change lookupBlockSym "malloc" heapAllocatorCarried.blocks = some (i, off) at hi
  have hlook : lookupBlockSym "malloc" heapAllocatorCarried.blocks = some (4, 0) := by decide
  rw [hlook] at hi
  simp only [Option.some.injEq, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl, rfl⟩
  have haddr : heapAllocatorCarried.fnAddr view "malloc" = tchMpl.base 22 := by
    simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]
    rfl
  have hbase : view.base 4 = tchMpl.base 22 := rfl
  have hprog : AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg view 4 svc =
      (heapAllocatorCarried.blockProgram view 4).withSvc svc := by
    unfold AppendWritableRechecked.VerifiedLibraries.Mallocng.mallocngBlockProg
    rfl
  rw [hprog, haddr, hbase] at hc
  have hc' := appendAllocator_withCarriedCL RlpTierCHeapPlaced.placeable hc
  refine subroutine_ok_of_steps_outcome ?_
  intro x R s0 hpc hrun hpre hsp _
  have hm : s0.mem ⊨
      ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
      ((ToBaseSpec.toSpec (mallocngMallocTightSpec mallocngIface svc γ
        (mallocngAddrsOfPlacement view)) (tchMpl.base 22)).pre x s0 ∗ R) := by
    have heq :
        (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
          (ToBaseSpec.toSpec (mallocngMallocTightSpec mallocngIface svc γ
            (mallocngAddrsOfPlacement view)) (tchMpl.base 22))).pre x s0 ∗ R =
        ⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
          ((ToBaseSpec.toSpec (mallocngMallocTightSpec mallocngIface svc γ
            (mallocngAddrsOfPlacement view)) (tchMpl.base 22)).pre x s0 ∗ R) := by
      dsimp only [MultiPlacedLib.withCodeLoaded]
      ac_rfl
    exact heq ▸ hpre
  rw [satisfies_pure_sepConj] at hm
  have hcl : ((heapAllocatorCarried.blockProgram view 4).withSvc svc).CodeLoaded s0.mem :=
    (appendAllocator_carried_loaded RlpTierCHeapPlaced.placeable hm.1 4 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hc' x R s0 hpc hrun hpre hsp hcl
  refine ⟨sf, Steps.of_sameHooks ?_ ?_ hs, hout⟩
  · intro pc
    rw [hno, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  · simpa only [Program.withSvc_svc] using hsvc.symm

end CaseStudies.AlloyRlp.Proofs
