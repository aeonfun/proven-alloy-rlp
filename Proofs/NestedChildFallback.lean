module

public import CaseStudies.AlloyRlp.Proofs.NestedChildScalarErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

@[simp, arm64_norm, wp_norm] theorem nestedChildSlow_call [RlpTierCHeapPlaced] :
    nestedChildPl10.base + 484#64 +
      (nestedChildPl10.ρ "alloy_rlp::decode::decode_integer_slow::<1>" -
        nestedChildPl10.base - 484#64) = nestedChildPl1.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<1>"
      alloyRlpTierCHeapMultiLib.blocks = some (1, 0) := by decide
  have ha : nestedChildPl10.ρ "alloy_rlp::decode::decode_integer_slow::<1>" =
      nestedChildPl1.base := by
    simp [nestedChildPl10, nestedChildPl1, MultiPlacedLib.blockPlacement,
      MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Registers which survive the real outlined scalar call on a child error.
The scalar helper may overwrite caller-saved registers, including x0. -/
def nestedChildCleanupStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Execute the actual BL into Tier C's scalar slow decoder and return to
its error-result dispatch. The error-only domain follows from the reviewed
scalar decoder; no allocation or scalar-success hypothesis is needed. -/
theorem nestedChild_fallback_call [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : U8Fallback bytes) (hb : bytes.length < 2^64)
    (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 708#64) s0
      (heapU8LoopLocals s0.sp p data capacity length bytes.length ∗
        inputBytes p bytes ∗ memRegion (s0.sp + 56#64) 16)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 (u8SlowTag bytes) ∧
          nestedChildCleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 16 ∗ inputBytes p bytes ∗
          ((s0.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (u8SlowTag bytes)) ∗
          memRegion (s0.sp + 64#64) 8)) := by
  have htag := (u8_fallback_model bytes hf).2
  have hsentinel : BitVec.ofNat 64 (u8SlowTag bytes) + 1#64 ≠ 0#64 := by bv_arith
  simp only [Reg.fp] at hfp
  unfold heapU8LoopLocals
  wp_cut_codeLoaded
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro _
  wp_call (nestedChildU8Slow_cross (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) bytes)
    (p, s0.sp + 24#64, s0.sp + 56#64)
  wp_steps
  wp_step
  wp_steps
  unfold nestedChildCleanupStable MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
