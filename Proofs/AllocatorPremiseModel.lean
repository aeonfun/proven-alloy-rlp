module

public import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseChecks
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryCodeModel
public import ProofLib.Disproof.ModelBuilder

/-! A satisfiable startup model at a valid placement, used to check that the
refutation search is testing reachable allocator entry preconditions. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Fix8Model
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof VerifiedLibraries VerifiedLibraries.Mallocng
open Proofs.PremiseChecks Proofs.AllocatorEntry

abbrev validView := heapAllocatorSparsePlacement allocatorHeapValidPlacement
abbrev validAddrs := mallocngAddrsOfPlacement validView
abbrev modelTp : BitVec 64 := 0x30000a4#64
abbrev modelSp : BitVec 64 := 0x2000000#64
abbrev modelBrk : BitVec 64 := 0x6000000#64
abbrev modelAuxv : BitVec 64 := 0x4000000#64
abbrev modelRand : BitVec 64 := 0x5000000#64

private def modelRegions : List DisproofRegion := [
  .roBytes validAddrs.sizeClasses mallocngSizeClassBytes,
  .roBytes validAddrs.debruijnFree mallocngDebruijn32Table,
  .roBytes validAddrs.medCntTab mallocngMedCntTabBytes,
  .roBytes validAddrs.smallCntTab mallocngSmallCntTabBytes,
  .roBytes validAddrs.debruijnAlloc mallocngDebruijn32Table,
  .rwBytes validAddrs.ctx (List.replicate 928 0#8),
  .rw32 validAddrs.lock 0#32,
  .rw32 validAddrs.replaced 0#32,
  .rw32 validAddrs.aaReplaced 0#32,
  .rw32 (modelTp - 0xa4#64) 0#32,
  .rw8 (validAddrs.libc + 3#64) 0#8,
  .rw64 (validAddrs.libc + 48#64) 4096#64,
  .rw64 (validAddrs.libc + 8#64) modelAuxv,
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
      MallocngStartupResources validAddrs modelTp ∗ stackFrameAt modelSp 1024 := by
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
  let F := MallocngRoTablesAt validAddrs ∗
    (validAddrs.ctx ↦ₛ List.replicate 928 0#8) ∗ (validAddrs.lock ↦₃₂ 0#32) ∗
    (validAddrs.replaced ↦₃₂ 0#32) ∗ (validAddrs.aaReplaced ↦₃₂ 0#32) ∗
    ((modelTp - 0xa4#64) ↦₃₂ 0#32) ∗ ((validAddrs.libc + 3#64) ↦₈ 0#8) ∗
    ((validAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ ((validAddrs.libc + 8#64) ↦₆₄ modelAuxv) ∗
    memRegion (modelSp - 1024#64) 1024
  refine Entails.trans (Q := F ∗ MallocngAuxvAt modelAuxv) ?_ ?_
  · refine Entails.trans ?_ (sepConj_mono_right (P := F) haux)
    dsimp only [F, MallocngRoTablesAt]
    sep_frame
  · dsimp only [F, MallocngRoTablesAt]
    rw [stackFrameAt_eq_memRegion modelSp 1024]
    sep_frame

private def modelPrograms : List Program :=
  heapAllocatorStockIndices.map (mallocngLib.blockProgram validView)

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

theorem guarded_model_loaded_startup :
    ∃ m : Memory, heapStockLoaded allocatorHeapValidPlacement heapAllocatorStockIndices m ∧
      m ⊨ MallocngStartupResources validAddrs modelTp ∗ stackFrameAt modelSp 1024 := by
  obtain ⟨m, hloaded, hres, _⟩ := codeImages_with_frame modelPrograms
    (buildRegionsMem (modelRegions.map DisproofRegion.toSpec))
    (DisproofRegion.listToSepProp modelRegions) modelPrograms_shape modelPrograms_separated
    (buildRegionsMem_satisfies modelRegions modelRegions_disjoint) modelCode_fresh
  exact ⟨m, (fun i hi => hloaded _ (List.mem_map.mpr ⟨i, hi, rfl⟩)),
    Satisfies.mono modelRegions_startup hres⟩


/-- Valid geometry and restricted loading coexist with actual startup resources. -/
theorem guarded_loaded_startup_exists :
    ∃ mpl : MultiPlacement, alloyRlpHeapMultiLib.Placeable mpl ∧
      ∃ m : Memory, heapStockLoaded mpl heapAllocatorStockIndices m ∧
        m ⊨ MallocngStartupResources
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) modelTp ∗
          stackFrameAt modelSp 1024 :=
  ⟨allocatorHeapValidPlacement, allocatorHeapValidPlacement_placeable, guarded_model_loaded_startup⟩

/-- The real ghost initialization also produces the allocator environment at
that guarded entry, rather than only a raw startup memory layout. -/
theorem guarded_entry_environment_exists :
    ∃ (γ : GhostName) (s : State),
      alloyRlpHeapMultiLib.Placeable allocatorHeapValidPlacement ∧
      heapStockLoaded allocatorHeapValidPlacement heapAllocatorStockIndices s.mem ∧
      s.mem ⊨ MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ validAddrs
        modelTp modelBrk mallocngZeroBudget [] s ∗ stackFrameAt modelSp 1024 := by
  obtain ⟨m, hstock, hstartup⟩ := guarded_model_loaded_startup
  have hinit := VerifiedLibraries.Mallocng.Proofs.mallocngInitResources_ok
    validAddrs modelTp modelBrk (by decide) (by decide)
      (by unfold MallocngBrkStartWf; decide)
  have hheap := Satisfies.of_bupd_frame_left hinit hstartup
  rw [sepExists_sepConj_left, satisfies_sepExists] at hheap
  obtain ⟨γ, hheap⟩ := hheap
  let s : State :=
    { mem := m
      pc := validView.base 4
      sp := modelSp
      tpidrEl0 := modelTp
      brkStart := modelBrk
      brk := modelBrk
      physMemAvail := 2^40 }
  refine ⟨γ, s, allocatorHeapValidPlacement_placeable, hstock, ?_⟩
  dsimp only [MallocngEnv]
  rw [sepConj_assoc, satisfies_pure_sepConj]
  exact ⟨⟨rfl, rfl⟩, hheap⟩

end CaseStudies.AlloyRlp.Proofs.Fix8Model
