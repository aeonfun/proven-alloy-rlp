module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact saved registers in decode_append's real 112-byte frame. -/
def tierCU64AppendSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 48#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x23) ∗ memRegion (sp + 72#64) 8 ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 88#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 104#64) ↦₆₄ entry.readReg64 .x19)

/-- Actual original callee entry through its complete prologue and initial
input-length load. No input content, header kind or vector shape is assumed. -/
theorem pure_tierCVecU64_append_enter [RlpTierCHeapPlaced] (s0 : State)
    (cursor p : BitVec 64) (length : Nat)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 28#64) s0
      ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = cursor ∧
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp - 112#64) 48 ∗ tierCU64AppendSaved (s0.sp - 112#64) s0)) := by
  simp only [Reg.x1] at hx1
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 112 48 64, memRegion_split_sub s0.sp 64 8 56,
      memRegion_split_sub s0.sp 56 8 48, memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64AppendSaved MallocngProcPreserved
  wp_steps
  wp_done

/-- The real shared Result-tag store and whole frame restoration. The tag
may represent success or any Rust decoding error. Unspecified Result payload
bytes retain ownership and no allocator/free call is inserted here. -/
theorem pure_tierCVecU64_append_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out tag : BitVec 64)
    (hpc : s0.pc = nestedPl0.base + 284#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = tag)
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
  simp only [Reg.x0, Reg.x8, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28] at hx0 hx8 hx24 hx25 hx26 hx27 hx28
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64AppendSaved CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  rw [memRegion_split s0.sp 48 64 (by decide),
    memRegion_split (s0.sp + 48#64) 8 56 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  wp_done

/-- The actual successful loop exit sets Rust's all-ones Ok discriminant
and branches to the proved shared return block. -/
theorem pure_tierCVecU64_append_success_tag [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl0.base + 708#64) (hrun : s0.status = .Running) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 284#64) s0 emp
      (sepPost (fun sf => sf = (s0.writeReg64 .x8 18446744073709551615#64).setPC (nestedPl0.base + 284#64)) emp) := by
  wp_steps
  wp_done

theorem tierCVecU64_append_enter [RlpTierCHeapPlaced] (s0 : State)
    (cursor p : BitVec 64) (length : Nat)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 28#64) s0
      ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        memRegion (s0.sp - 112#64) 112)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = cursor ∧
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp - 112#64) 48 ∗ tierCU64AppendSaved (s0.sp - 112#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_enter s0 cursor p length hpc hrun hsp hx1

theorem tierCVecU64_append_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out tag : BitVec 64)
    (hpc : s0.pc = nestedPl0.base + 284#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = tag)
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
  exact pure_tierCVecU64_append_return entry s0 out tag hpc hrun hsp hx0 hx8 hx24 hx25 hx26 hx27 hx28 hv

end CaseStudies.AlloyRlp.Proofs
