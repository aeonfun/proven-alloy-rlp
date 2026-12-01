module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaErrMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaErr 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [568 → 580]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_meta_errno [RlpTierCHeapPlaced] :
    tierCMetaErrPl25.base + 568#64 +
      (tierCMetaErrPl25.ρ "__errno_location" - tierCMetaErrPl25.base - 568#64) = tierCVmPl20.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpTierCHeapMultiLib.blocks = some (20, 0) := by decide
  have ha : tierCMetaErrPl25.ρ "__errno_location" = tierCVmPl20.base := by
    simp [tierCMetaErrPl25, tierCVmPl20, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real failed-promotion continuation calls the original TLS leaf,
reads its exact errno word and distinguishes ENOSYS from ordinary failure.
The caller's frame, context and all VM/process fields are unchanged. -/
theorem tierCAllocatorVm_meta_errno_dispatch [RlpTierCHeapPlaced] (s0 : State)
    (errno : BitVec 32)
    (hpc : s0.pc = tierCMetaErrPl25.base + 568#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaErrPC25.rebase tierCMetaErrPl25.base (fun _ => none))
      (tierCMetaErrPl25.base + (if errno = 38#32 then 672#64 else 584#64)) s0
      ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) := by
  wp_step
  wp_call_block tierCAllocatorVm_errno_ok ()
  simp only [MallocngProcPreserved] at *
  by_cases he : errno = 38#32
  · subst errno
    wp_steps
    wp_done
  · simp only [he, ↓reduceIte]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
