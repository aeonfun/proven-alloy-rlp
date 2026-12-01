module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaPendingCaller

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCLargeMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCLarge 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [480 → 508]

@[simp, arm64_norm, wp_norm] theorem tierCLarge_mmap_target [RlpTierCHeapPlaced] :
    tierCLargePl27.base + 508#64 +
      (tierCLargePl27.ρ "__mmap" - tierCLargePl27.base - 508#64) = tierCVmPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have he : tierCLargePl27.ρ "__mmap" = tierCVmPl33.base := by
    simp [tierCLargePl27, tierCVmPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- Actual large-malloc setup, BL, standard mmap wrapper/errno tail and RET.
The code requests req+20 before allocating metadata. Exact zero bytes, mapping
reservation, permissions and physical debit are retained; genuine OOM is
checked rather than replaced with an allocation-success premise. -/
theorem tierCAllocatorVm_malloc_large_map [RlpTierCHeapPlaced]
    (s0 : State) (req : Nat) (errno : BitVec 32)
    (hreq : req ≤ MallocngMaxAllocSize)
    (hx20 : (s0.readReg64 .x20).toNat = req)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (tierCLargePl27.base + 512#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 (s0.readReg64 .x20 + 20#64)) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno (req + 20)).post () s0 sf))
      (fun sf => (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno (req + 20)).onOom () s0 sf) := by
  have hmax : req + 20 ≤ 2^63 - 2 := by unfold MallocngMaxAllocSize at hreq; omega
  have hadd : (s0.readReg64 .x20 + 20#64).toNat = req + 20 := by
    rw [BitVec.toNat_add, hx20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  iterate 8 wp_step
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (P := tierCLargePC27.rebase tierCLargePl27.base (fun _ => none)) (j := 33) (by decide)
    (tierCAllocatorVm_mmapRw_ok s0.tpidrEl0 errno (req + 20) (by omega) hmax)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapRwSpec,
      stackFrame, arm64_norm, hcl, and_self, pure_true, emp_sepConj, hadd]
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
theorem tierCAllocatorVm_malloc_large_map_total [RlpTierCHeapPlaced]
    (s0 : State) (req : Nat) (errno : BitVec 32)
    (hreq : req ≤ MallocngMaxAllocSize) (hx20 : (s0.readReg64 .x20).toNat = req)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hgap : MallocngHasGap s0.mem (pageAlignUp (req + 20)))
    (hphys : pageAlignUp (req + 20) ≤ s0.physMemAvail) :
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (tierCLargePl27.base + 512#64) s0
      (stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 (s0.readReg64 .x20 + 20#64)) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapRwSpec s0.tpidrEl0 errno (req + 20)).post () s0 sf)) := by
  refine tierCAllocatorVm_without_oom
    (tierCAllocatorVm_malloc_large_map s0 req errno hreq hx20 hpc hrun hsp hcl) ?_
  intro sf R hm
  exact tierCAllocatorVm_mmapRw_oom_false s0.tpidrEl0 errno (req + 20) s0 sf R hgap hphys hm

end CaseStudies.AlloyRlp.Proofs
