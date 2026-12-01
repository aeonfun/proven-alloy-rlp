module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialResources
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMunmap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem free_munmap_target [RlpTierCHeapPlaced] :
    tierCFreePl24.base + 748#64 +
      (tierCFreePl24.ρ "munmap" - tierCFreePl24.base - 748#64) = tierCVmPl37.base := by
  have hl : lookupBlockSym "munmap" alloyRlpTierCHeapMultiLib.blocks = some (37, 0) := by decide
  have he : tierCFreePl24.ρ "munmap" = tierCVmPl37.base := by
    simp [tierCFreePl24, tierCVmPl37, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_arith

/-- The actual libc_free BL into stock munmap, complete VM-wait/syscall/
return leaves and RET to errno restoration. Exact physical conservation,
permission deletion and every callee-saved register are retained. -/
theorem free_munmap_call [RlpTierCHeapPlaced]
    (s0 : State) (addr : BitVec 64) (len : Nat)
    (hpos : 0 < len) (hal : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + pageAlignUp len ≤ 2^48)
    (hpc : s0.pc = tierCFreePl24.base + 748#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = addr) (h1 : (s0.readReg64 .x1).toNat = len)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 752#64) s0
      (stackFrame s0 64 ∗ memRegion addr (pageAlignUp len) ∗ memMapped addr (pageAlignUp len))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.readReg64 .x0 = 0#64 ∧
        sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp len)).perm ∧
        sf.physMemAvail = s0.physMemAvail + s0.mem.countRw addr (pageAlignUp len) ∧
        (∀ a, (a - addr).toNat < pageAlignUp len → sf.mem.perm a = none) ∧
        physPlusRw sf = physPlusRw s0 ∧ (Q ⊢ stackFrame s0 64)) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (P := tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
    (j := 37) (by decide) (tierCAllocatorVm_munmap_ok addr len hpos hal hfit)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  wp_step
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMunmapSpec, stackFrame, arm64_norm,
      h0, h1, hcl, and_self, pure_true, emp_sepConj]
    exact Satisfies.of_entails hm (by sep_entail)
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMunmapSpec, stackFrame, arm64_norm, sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hproc, hbrk, hzero, hdelta, hperm, hphys, hfree, hcon⟩
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, by simpa only [CalleeSavedPreserved, arm64_norm] using hcsf,
      hproc, hbrk, hzero, hperm, hphys, hfree, hcon, by sep_entail⟩
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)

end CaseStudies.AlloyRlp.Proofs.TierCFree
