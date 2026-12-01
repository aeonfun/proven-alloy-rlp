module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaPendingCaller
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootSize

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCGroupMapMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupMap 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [1084 → 1108]

@[simp, arm64_norm, wp_norm] theorem tierCGroupMap_mmap_target [RlpTierCHeapPlaced] :
    tierCGroupMapPl26.base + 1108#64 +
      (tierCGroupMapPl26.ρ "__mmap" - tierCGroupMapPl26.base - 1108#64) = tierCVmPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have he : tierCGroupMapPl26.ρ "__mmap" = tierCVmPl33.base := by
    simp [tierCGroupMapPl26, tierCVmPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- Actual root-group mapping setup, BL, standard mmap/errno wrapper and RET.
Exact zero bytes, mapping permissions/reservation and physical debit are
retained. Genuine OOM is recorded at the actual wrapper entry. -/
theorem tierCAllocatorVm_group_root_map [RlpTierCHeapPlaced]
    (s0 : State) (len : Nat) (errno : BitVec 32)
    (hpos : 0 < len) (hlen : len ≤ 1048576)
    (hx26 : (s0.readReg64 .x26).toNat = len)
    (hpc : s0.pc = tierCGroupMapPl26.base + 1084#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCGroupMapPC26.rebase tierCGroupMapPl26.base (fun _ => none))
      (tierCGroupMapPl26.base + 1112#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno len).post () s0 sf))
      (fun sf => (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno len).onOom () s0 sf) := by
  have hmax : len ≤ 2^63 - 2 := by omega
  iterate 7 wp_step
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (P := tierCGroupMapPC26.rebase tierCGroupMapPl26.base (fun _ => none)) (j := 33) (by decide)
    (tierCAllocatorVm_mmapRw_ok s0.tpidrEl0 errno len (by omega) hmax)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapRwSpec,
      stackFrame, arm64_norm, hcl, and_self, pure_true, emp_sepConj, hx26]
    exact Satisfies.of_entails hm (by sep_entail)
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    refine SepWP.done hpcf hrunf ⟨hspf, ?_, ?_⟩
    · simpa only [CalleeSavedPreserved, arm64_norm] using hcsf
    · simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapRwSpec,
        MallocngProcPreserved, stackFrame, arm64_norm, sepConj_emp]
      exact Entails.refl _
  · intro R sf hs hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapRwSpec,
      arm64_norm, satisfies_pure_sepConj] at hm ⊢
    exact ⟨hm.1, hm.2⟩

/-- Local physical room and VA gap exclude only the actual wrapper's OOM.
These obligations are derived from the original reviewed allowance at entry. -/
theorem tierCAllocatorVm_group_root_map_total [RlpTierCHeapPlaced]
    (s0 : State) (len : Nat) (errno : BitVec 32)
    (hpos : 0 < len) (hlen : len ≤ 1048576) (hx26 : (s0.readReg64 .x26).toNat = len)
    (hpc : s0.pc = tierCGroupMapPl26.base + 1084#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hgap : MallocngHasGap s0.mem (pageAlignUp len))
    (hphys : pageAlignUp len ≤ s0.physMemAvail) :
    SepWP (tierCGroupMapPC26.rebase tierCGroupMapPl26.base (fun _ => none))
      (tierCGroupMapPl26.base + 1112#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno len).post () s0 sf)) := by
  refine tierCAllocatorVm_without_oom
    (tierCAllocatorVm_group_root_map s0 len errno hpos hlen hx26 hpc hrun hsp hcl) ?_
  intro sf R hm
  exact tierCAllocatorVm_mmapRw_oom_false s0.tpidrEl0 errno len s0 sf R hgap hphys hm

end CaseStudies.AlloyRlp.Proofs
