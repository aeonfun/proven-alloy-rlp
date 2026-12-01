module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original CMN/branch after an equal-size skip or a returned mremap. The
real MAP_FAILED value routes to the proved malloc/copy/free fallback; every
other result enters the proved metadata update. All resources are preserved. -/
theorem realloc_mremap_result_dispatch [RlpTierCHeapPlaced]
    (s0 : State) (result : BitVec 64)
    (hpc : s0.pc = tierCReallocPl31.base + 860#64) (hrun : s0.status = .Running)
    (h0 : s0.readReg64 .x0 = result) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + (if result = BitVec.allOnes 64 then 608#64 else 868#64)) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧
        sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = result) emp) := by
  have hCmp := TierCReallocMremap.cmn_x0_neg1_iff result
  unfold MallocngProcPreserved CalleeSavedPreserved
  by_cases he : result = BitVec.allOnes 64
  · have hFlag : result + 1#64 = 0#64 := by rw [he]; decide
    simp only [he, ↓reduceIte]
    wp_steps 2
    wp_done
  · have hFlag : result + 1#64 ≠ 0#64 := by
      have hOnes : BitVec.allOnes 64 = -1#64 := by decide
      rw [hOnes] at he
      bv_omega
    simp only [he, ↓reduceIte]
    wp_steps 2
    wp_done

/-- The original post-mremap unconditional branch returns to its real
CMN/decision join without changing any resource or register. -/
theorem realloc_mremap_call_join [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCReallocPl31.base + 992#64) (hrun : s0.status = .Running) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 860#64) s0 emp
      (sepPost (fun sf => sf = s0.setPC (tierCReallocPl31.base + 860#64)) emp) := by
  wp_step
  wp_done

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
