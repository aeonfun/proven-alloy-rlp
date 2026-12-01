module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeWriteEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeSaveSlots (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 80#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 88#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x28) ∗ ((sp + 104#64) ↦₆₄ entry.readReg64 .x27) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x26) ∗ ((sp + 120#64) ↦₆₄ entry.readReg64 .x25) ∗
    ((sp + 128#64) ↦₆₄ entry.readReg64 .x24) ∗ ((sp + 136#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 144#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 152#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 160#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 168#64) ↦₆₄ entry.readReg64 .x19)

theorem nestedEncodeSaved_slots (sp : BitVec 64) (entry : State) :
    nestedEncodeSaved sp entry = memRegion sp 80 ∗ nestedEncodeSaveSlots sp entry := rfl

/-- Actual post-free epilogue restores every saved register, the full
144-byte frame and the return address. -/
theorem pure_nestedVec_encode_return [RlpTierCHeapPlaced] (entry s0 : State)
    (hpc : s0.pc = nestedPl15.base + 1196#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx22 : s0.readReg64 .x22 = 0#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedEncodeSaveSlots s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion (s0.sp + 80#64) 96)) := by
  simp only [Reg.x22] at hx22
  unfold nestedEncodeSaveSlots
  wp_steps
  rw [memRegion_split (s0.sp + 80#64) 8 88 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64) 8 64 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 80#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
