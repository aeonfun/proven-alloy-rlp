module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFrame

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual scalar-error Result stores and full shared callee-frame return.
Only the ordinal is observed; the owned Result payload remains unspecified. -/
theorem pure_tierCVecU64_append_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out tag : BitVec 64)
    (hpc : s0.pc = nestedPl0.base + 756#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx19 : s0.readReg64 .x19 = tag)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 48 ∗ tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ (out ↦₆₄ tag) ∗ memRegion (out + 8#64) 16)) := by
  simp only [Reg.x0, Reg.x19, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28] at hx0 hx19 hx24 hx25 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide), memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64AppendSaved CalleeSavedPreserved MallocngProcPreserved
  repeat' (first | wp_done | wp_step)

/-- The standard-handler theorem additionally preserves every VM field. -/
theorem tierCVecU64_append_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out tag : BitVec 64)
    (hpc : s0.pc = nestedPl0.base + 756#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx19 : s0.readReg64 .x19 = tag)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 48 ∗ tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
          MallocngProcPreserved s0 sf)
          (memRegion s0.sp 112 ∗ (out ↦₆₄ tag) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_error_return entry s0 out tag hpc hrun hsp hx0 hx19
    hx24 hx25 hx26 hx27 hx28 hv

end CaseStudies.AlloyRlp.Proofs
