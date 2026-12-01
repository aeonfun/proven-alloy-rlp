module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReturn
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderProcess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option Elab.async false

/-- Actual payload exhaustion sets the success discriminant, then restores
the complete saved frame and returns. -/
theorem appendCore_return_success_pure [RlpTierCHeapPlaced] (entry s0 : State) (out : BitVec 64)
    (hpc : s0.pc = tchPl0.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hcs : ∀ r ∈ ([.x24, .x25, .x26, .x27, .x28] : List Reg),
      s0.readReg64 r = entry.readReg64 r)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 48 ∗ appendCoreSaved s0.sp entry ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16)) := by
  append_core_return_facts
  simp only [Reg.x0, Reg.x8] at hx0
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro oldTag
  unfold appendCoreSaved
  wp_steps
  append_core_return_finish


end CaseStudies.AlloyRlp.Proofs
