module

public import CaseStudies.AlloyRlp.Proofs.NestedChildReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The two actual child-error epilogues, for skipped free and successful
stock free respectively. The Rust error result and any caller resources can
remain framed while all saved registers, the frame and LR are restored. -/
theorem pure_nestedChild_restore [RlpTierCHeapPlaced] (entry s0 : State) (afterFree : Bool)
    (hpc : s0.pc = nestedChildPl10.base + (if afterFree then 784#64 else 616#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedChildSaved s0.sp entry)
      (sepPost (fun sf => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf) (memRegion (s0.sp + 80#64) 48)) := by
  simp only [Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx23 hx24 hx25 hx26 hx27 hx28
  unfold nestedChildSaved CalleeSavedPreserved MallocngProcPreserved
  rw [memRegion_split (s0.sp + 80#64) 8 40 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  cases afterFree <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc
  all_goals
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
