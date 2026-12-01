module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendCoreSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 48#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 56#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x23) ∗ memRegion (sp + 72#64) 8 ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 88#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x19)

set_option hygiene false in
macro "append_core_return_facts" : tactic =>
  `(tactic| (
    have h24 := hcs .x24 (by simp)
    have h25 := hcs .x25 (by simp)
    have h26 := hcs .x26 (by simp)
    have h27 := hcs .x27 (by simp)
    have h28 := hcs .x28 (by simp)))

set_option hygiene false in
macro "append_core_return_finish" : tactic =>
  `(tactic| (
    rw [memRegion_split s0.sp 48 64 (by decide),
      memRegion_split (s0.sp + 48#64) 8 56 (by decide),
      memRegion_split (s0.sp + 48#64 + 8#64) 8 48 (by decide),
      memRegion_split (s0.sp + 48#64 + 8#64 + 8#64) 8 40 (by decide),
      memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (s0.sp + 48#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    unfold CalleeSavedPreserved MallocngProcPreserved
    wp_done))

/-- Return a header error or success discriminant through the real common
epilogue. The vector, all initialized values, and all spare bytes can remain
in the separating frame. -/
theorem appendCore_return_tag [RlpTierCHeapPlaced] (entry s0 : State) (out : BitVec 64) (tag : Nat)
    (hpc : s0.pc = tchPl0.base + 284#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 tag)
    (hcs : ∀ r ∈ ([.x24, .x25, .x26, .x27, .x28] : List Reg),
      s0.readReg64 r = entry.readReg64 r)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 48 ∗ appendCoreSaved s0.sp entry ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ (out ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (out + 8#64) 16)) := by
  append_core_return_facts
  simp only [Reg.x0, Reg.x8] at hx0 hx8
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro oldTag
  unfold appendCoreSaved
  wp_steps
  append_core_return_finish

/-- A malformed child returns its error discriminant and payload through the
actual error epilogue. No allocation is freed, and no vector word is reset. -/
theorem appendCore_return_error [RlpTierCHeapPlaced] (entry s0 : State) (out : BitVec 64)
    (tag detail length : Nat)
    (hpc : s0.pc = tchPl0.base + 756#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 tag)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 detail)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 length)
    (hcs : ∀ r ∈ ([.x24, .x25, .x26, .x27, .x28] : List Reg),
      s0.readReg64 r = entry.readReg64 r)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 48 ∗ appendCoreSaved s0.sp entry ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ (out ↦₆₄ BitVec.ofNat 64 tag) ∗
          ((out + 8#64) ↦₆₄ BitVec.ofNat 64 detail) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  append_core_return_facts
  simp only [Reg.x0, Reg.x8, Reg.x19, Reg.x20] at hx0 hx8 hx19 hx20
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide),
    memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold appendCoreSaved
  wp_steps
  append_core_return_finish

end CaseStudies.AlloyRlp.Proofs
