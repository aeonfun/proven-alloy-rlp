module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocRoutes
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMremap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem realloc_mremap_target [RlpTierCHeapPlaced] :
    tierCReallocPl31.base + 988#64 +
      (tierCReallocPl31.ρ "__mremap" - tierCReallocPl31.base - 988#64) = tierCVmPl36.base := by
  have hl : lookupBlockSym "__mremap" alloyRlpTierCHeapMultiLib.blocks = some (36, 0) := by decide
  have he : tierCReallocPl31.ρ "__mremap" = tierCVmPl36.base := by
    simp [tierCReallocPl31, tierCVmPl36, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_arith

/-- Original realloc BL, complete stock MAYMOVE wrapper/syscall/errno leaves
and RET. Actual current physical funding excludes genuine OOM, while all
recoverable failures and successful moves remain in the precise return post. -/
theorem realloc_mremap_call_funded [RlpTierCHeapPlaced]
    (s0 : State) (addr : BitVec 64) (errno : BitVec 32) (bs : List (BitVec 8))
    (oldLen newLen : Nat)
    (hbs : bs.length = oldLen) (hpos : 0 < oldLen) (halOld : 4096 ∣ oldLen)
    (halAddr : 4096 ∣ addr.toNat) (hfit : addr.toNat + oldLen ≤ 2^48)
    (hnew : 0 < newLen) (hfund : pageAlignUp newLen ≤ s0.physMemAvail + oldLen)
    (hpc : s0.pc = tierCReallocPl31.base + 988#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = addr) (h1 : (s0.readReg64 .x1).toNat = oldLen)
    (h2 : (s0.readReg64 .x2).toNat = newLen) (h3 : s0.readReg32 .x3 = 1#32)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 992#64) s0
      (stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (addr ↦ₛ bs) ∗ memMapped addr oldLen)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCAllocatorVmMremapSpec s0.tpidrEl0 addr errno bs oldLen newLen).post () s0 sf)) := by
  simp only [State.readReg32, Reg.x3] at h3
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (P := tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (j := 36) (by decide)
    (tierCAllocatorVm_mremap_ok s0.tpidrEl0 addr errno bs oldLen newLen
      hbs hpos halOld halAddr hfit hnew)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  wp_step
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMremapSpec,
      stackFrame, arm64_norm, h0, h1, h2, h3, hcl, and_self, pure_true, emp_sepConj]
    exact Satisfies.of_entails hm (by sep_entail)
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    refine SepWP.done hpcf hrunf ⟨hspf, ?_, ?_⟩
    · simpa only [CalleeSavedPreserved, arm64_norm] using hcsf
    · simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMremapSpec,
        MallocngProcPreserved, stackFrame, arm64_norm, sepConj_emp]
      exact Entails.refl _
  · intro R sf hs hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMremapSpec,
      arm64_norm, satisfies_pure_sepConj] at hm
    rcases hm.1 with ⟨_, _, _, _, _, hTooSmall, hPhys⟩
    exact False.elim (by omega)

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
