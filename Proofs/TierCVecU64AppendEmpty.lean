module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual original canonical empty-list path never inspects the RawVec.
It advances the caller cursor by one, stores Ok, and restores the whole ABI. -/
theorem pure_tierCVecU64_append_empty [RlpTierCHeapPlaced] (s0 : State)
    (suffix : List UInt8) (cursor p out : BitVec 64)
    (hb : (192 :: suffix).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (192 :: suffix) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (192 :: suffix).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (192 :: suffix) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          memRegion (s0.sp - 112#64) 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16)) := by
  have hn : BitVec.ofNat 64 (suffix.length + 1) ≠ 0#64 := by
    simp only [List.length_cons] at hb; bv_arith
  have hr : BitVec.ofNat 64 (suffix.length + 1) - 1#64 = BitVec.ofNat 64 suffix.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes CalleeSavedPreserved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons, List.length_cons]
  repeat' (first | wp_done | wp_step)

/-- Standard-handler form retains exact VM preservation, so the full heap
context and every existing vector allocation frame through the empty path. -/
theorem tierCVecU64_append_empty [RlpTierCHeapPlaced] (s0 : State)
    (suffix : List UInt8) (cursor p out : BitVec 64)
    (hb : (192 :: suffix).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (192 :: suffix) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (192 :: suffix).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
          (inputBytes p (192 :: suffix) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
            ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
            memRegion (s0.sp - 112#64) 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_empty s0 suffix cursor p out hb hpc hrun hsp hx0 hx1

end CaseStudies.AlloyRlp.Proofs
