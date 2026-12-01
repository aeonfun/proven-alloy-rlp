import CaseStudies.AlloyRlp.Proofs.AllocatorEntryPlacementSupport
import CaseStudies.AlloyRlp.Spec.AllocatorContract
import ProofLib.Disproof.ModelBuilder
import CaseStudies.AlloyRlp.Proofs.AllocatorEntryCodeModel
import VerifiedLibraries.Mallocng.Proofs.Top

/-! A countermodel to the exact reviewed universal allocator premise.
The sparse placement quantifier allows out-of-range relocations, and the
restricted loading predicate does not exclude them. We construct all retained
code, real startup resources, ghost initialization, and stack ownership;
free(NULL) then executes an immutable self-loop. No specification is changed. -/

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries VerifiedLibraries.Mallocng

private abbrev badView := heapAllocatorSparsePlacement freeOutOfRangePlacement
private abbrev badAddrs := mallocngAddrsOfPlacement badView
private abbrev modelTp : BitVec 64 := 0x30000a4#64
private abbrev modelSp : BitVec 64 := 0x2000000#64
private abbrev modelBrk : BitVec 64 := 0x6000000#64
private abbrev modelAuxv : BitVec 64 := 0x4000000#64
private abbrev modelRand : BitVec 64 := 0x5000000#64

private def modelRegions : List DisproofRegion := [
  .roBytes badAddrs.sizeClasses mallocngSizeClassBytes,
  .roBytes badAddrs.debruijnFree mallocngDebruijn32Table,
  .roBytes badAddrs.medCntTab mallocngMedCntTabBytes,
  .roBytes badAddrs.smallCntTab mallocngSmallCntTabBytes,
  .roBytes badAddrs.debruijnAlloc mallocngDebruijn32Table,
  .rwBytes badAddrs.ctx (List.replicate 928 0#8),
  .rw32 badAddrs.lock 0#32,
  .rw32 badAddrs.replaced 0#32,
  .rw32 badAddrs.aaReplaced 0#32,
  .rw32 (modelTp - 0xa4#64) 0#32,
  .rw8 (badAddrs.libc + 3#64) 0#8,
  .rw64 (badAddrs.libc + 48#64) 4096#64,
  .rw64 (badAddrs.libc + 8#64) modelAuxv,
  .rw64 modelAuxv 25#64,
  .rw64 (modelAuxv + 8#64) modelRand,
  .rw64 (modelAuxv + 16#64) 0#64,
  .rw64 (modelAuxv + 24#64) 0#64,
  .rwBytes (modelRand + 8#64) (List.replicate 8 0#8),
  .rwRegion (modelSp - 1024#64) 1024 ]

private theorem modelRegions_disjoint :
    RegionsPairwiseDisjointB (modelRegions.map DisproofRegion.toSpec) = true := by
  decide +kernel

private theorem modelRegions_startup :
    DisproofRegion.listToSepProp modelRegions ⊢
      MallocngStartupResources badAddrs modelTp ∗ stackFrameAt modelSp 1024 := by
  dsimp only [modelRegions, DisproofRegion.listToSepProp, DisproofRegion.toSepProp,
    MallocngStartupResources, MallocngRoTablesAt, MallocngRuntime]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right modelAuxv
  apply Entails.sepExists_right 0#32
  -- Auxiliary vector: no prefix/suffix entries, one AT_RANDOM, one AT_NULL.
  have haux :
      (modelAuxv ↦₆₄ 25#64) ∗ ((modelAuxv + 8#64) ↦₆₄ modelRand) ∗
      ((modelAuxv + 16#64) ↦₆₄ 0#64) ∗ ((modelAuxv + 24#64) ↦₆₄ 0#64) ∗
      ((modelRand + 8#64) ↦ₛ List.replicate 8 0#8) ⊢ MallocngAuxvAt modelAuxv := by
    dsimp only [MallocngAuxvAt]
    apply Entails.sepExists_right ([] : List (BitVec 64 × BitVec 64))
    apply Entails.sepExists_right ([] : List (BitVec 64 × BitVec 64))
    apply Entails.sepExists_right modelRand
    apply Entails.sepExists_right 0#64
    apply Entails.sepExists_right (List.replicate 8 0#8)
    refine Entails.pure_right (by decide) ?_
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil, pointsToWords64_cons,
      pointsToWords64_nil, sepConj_emp]
    have hadd : modelAuxv + 8#64 + 8#64 = modelAuxv + 16#64 := by decide
    rw [hadd, show modelAuxv + 16#64 + 8#64 = modelAuxv + 24#64 by decide]
    sep_frame
  let F := MallocngRoTablesAt badAddrs ∗
    (badAddrs.ctx ↦ₛ List.replicate 928 0#8) ∗ (badAddrs.lock ↦₃₂ 0#32) ∗
    (badAddrs.replaced ↦₃₂ 0#32) ∗ (badAddrs.aaReplaced ↦₃₂ 0#32) ∗
    ((modelTp - 0xa4#64) ↦₃₂ 0#32) ∗ ((badAddrs.libc + 3#64) ↦₈ 0#8) ∗
    ((badAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((badAddrs.libc + 8#64) ↦₆₄ modelAuxv) ∗
    memRegion (modelSp - 1024#64) 1024
  refine Entails.trans (Q := F ∗ MallocngAuxvAt modelAuxv) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_right (P := F) haux)
    dsimp only [F, MallocngRoTablesAt]
    sep_frame
  · dsimp only [F, MallocngRoTablesAt]
    rw [stackFrameAt_eq_memRegion modelSp 1024]
    sep_frame

private def modelPrograms : List Program :=
  heapAllocatorStockIndices.map (mallocngLib.blockProgram badView)

private theorem modelPrograms_shape :
    ∀ p ∈ modelPrograms, p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2 ^ 64 := by
  have h : modelPrograms.all (fun p =>
      decide (p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2 ^ 64)) = true := by
    decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem modelPrograms_separated : modelPrograms.Pairwise CodeImageSeparated := by
  change modelPrograms.Pairwise (fun p q =>
    p.base.toNat + p.code.length ≤ q.base.toNat ∨ q.base.toNat + q.code.length ≤ p.base.toNat)
  decide +kernel

private theorem modelPrograms_regions_disjoint :
    (modelPrograms.all fun p => (modelRegions.map DisproofRegion.toSpec).all fun r =>
      (MemRegionSpec.mk p.base p.code.length Perm.rx []).disjointB r) = true := by
  decide +kernel

private theorem modelCode_fresh :
    ∀ p ∈ modelPrograms, ∀ a, InRegion p.base p.code.length a →
      (buildRegionsMem (modelRegions.map DisproofRegion.toSpec)).perm a = none := by
  intro p hp a ha
  apply buildRegionsMem_perm_none
  intro r hr
  have hd := (MemRegionSpec.disjointB_iff _ _).mp
    (List.all_eq_true.mp (List.all_eq_true.mp modelPrograms_regions_disjoint p hp) r hr)
  exact ProofLib.Disproof.DisjointRegions.not_inRegion_right hd (by change p.code.length ≤ 2 ^ 64; have := (modelPrograms_shape p hp).2; omega) ha

private theorem model_loaded_startup :
    ∃ m : Memory, heapStockLoaded freeOutOfRangePlacement heapAllocatorStockIndices m ∧
      m ⊨ MallocngStartupResources badAddrs modelTp ∗ stackFrameAt modelSp 1024 := by
  obtain ⟨m, hloaded, hres, _⟩ := codeImages_with_frame modelPrograms
    (buildRegionsMem (modelRegions.map DisproofRegion.toSpec))
    (DisproofRegion.listToSepProp modelRegions) modelPrograms_shape modelPrograms_separated
    (buildRegionsMem_satisfies modelRegions modelRegions_disjoint) modelCode_fresh
  exact ⟨m, (fun i hi => hloaded _ (List.mem_map.mpr ⟨i, hi, rfl⟩)),
    Satisfies.mono modelRegions_startup hres⟩

/-- The exact universal target is false: without placement validity it includes
an actually loadable free(NULL) self-loop with a fully initialized allocator
environment and the required stack resources. -/
theorem allocatorContract_badPlacement_false :
    ¬ AllocatorContract mallocngIface freeOutOfRangePlacement := by
  intro halloc
  obtain ⟨m, hstock, hstartup⟩ := model_loaded_startup
  have hinit := mallocngIfaceFacts_ok.init_resources badAddrs modelTp modelBrk
    (by decide) (by decide) (by unfold MallocngBrkStartWf; decide)
  have hheap := Satisfies.of_bupd_frame_left hinit hstartup
  rw [sepExists_sepConj_left, satisfies_sepExists] at hheap
  obtain ⟨γ, hheap⟩ := hheap
  let s : State :=
    { mem := m
      pc := 0x3b000#64
      sp := modelSp
      tpidrEl0 := modelTp
      brkStart := modelBrk
      brk := modelBrk }
  have hfree := halloc.free_ok γ
  rw [subroutine_ok_iff] at hfree
  let x := (0#64, modelSp, (0 : Nat), modelTp, modelBrk, mallocngZeroBudget,
    ([] : List (BitVec 64 × Nat)))
  have hpre : s.mem ⊨
      (withStockCL freeOutOfRangePlacement heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorFreeSpec mallocngIface γ badAddrs) (badView.base 3))).pre x s ∗ emp := by
    dsimp only [withStockCL, ToBaseSpec.toSpec, allocatorFreeSpec]
    simp only [sepConj_emp]
    have henv : m ⊨ MallocngEnv mallocngIface γ badAddrs modelTp modelBrk
        mallocngZeroBudget [] s ∗ stackFrameAt modelSp 1024 := by
      dsimp only [MallocngEnv]
      rw [sepConj_assoc, satisfies_pure_sepConj]
      exact ⟨⟨rfl, rfl⟩, hheap⟩
    simpa [x, s, State.readReg64, RegFile.read, RegFile.empty, MallocngFreeableBlock, mallocngStackBytes,
      MallocngEnv, sepConj_assoc, satisfies_sepConj_pure] using
      (show m ⊨ (MallocngEnv mallocngIface γ badAddrs modelTp modelBrk
        mallocngZeroBudget [] s ∗ stackFrameAt modelSp 1024) ∗
          ⌜heapStockLoaded freeOutOfRangePlacement heapAllocatorStockIndices m⌝ from
        (satisfies_sepConj_pure _ _ _).mpr ⟨henv, hstock⟩)
  have hout := hfree x emp s (by change (0x3b000#64) = badView.base 3; decide) rfl hpre
    (by change (0x2000000#64 &&& 15#64 == 0#64) = true; decide)
  exact freeOutOfRange_no_outcome (s := s) rfl rfl
    (by change (0x3b000#64) ≠ 0#64; decide) (hstock 3 (by decide)) hout

/-- Consequently the requested premise-free universal theorem cannot hold for
the unchanged allocator contract. -/
theorem allocatorContract_not_forall : ¬ (∀ mpl, AllocatorContract mallocngIface mpl) :=
  fun h => allocatorContract_badPlacement_false (h freeOutOfRangePlacement)

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
