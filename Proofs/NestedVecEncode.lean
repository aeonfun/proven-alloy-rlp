module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 15 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 319 rebase rho sub [0 → 1272]

def nestedEncodeSaved (sp : BitVec 64) (entry : State) : SepProp :=
  memRegion sp 80 ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 88#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x28) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x27) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x26) ∗
    ((sp + 120#64) ↦₆₄ entry.readReg64 .x25) ∗
    ((sp + 128#64) ↦₆₄ entry.readReg64 .x24) ∗
    ((sp + 136#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 144#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 152#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 160#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 168#64) ↦₆₄ entry.readReg64 .x19)

@[simp, arm64_norm, wp_norm] theorem nestedEncode_input_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 48#64 +
      (nestedPl15.ρ "alloy_rlp_verified::tier_c_heap::nested_input" - nestedPl15.base - 48#64) =
        nestedMpl.base 9 := by
  have hl : lookupBlockSym "alloy_rlp_verified::tier_c_heap::nested_input"
      alloyRlpTierCHeapMultiLib.blocks = some (9, 0) := by decide
  have ha : nestedPl15.ρ "alloy_rlp_verified::tier_c_heap::nested_input" = nestedMpl.base 9 := by
    simp [nestedPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The actual nested encoder entry, full 176-byte frame, and real owned-copy call. -/
theorem nestedVec_encode_enter [RlpTierCHeapPlaced] (s0 : State)
    (input output : BitVec 64) (length : Nat)
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = input) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 length)
    (hx2 : s0.readReg64 .x2 = output) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 9) s0
      (memRegion (s0.sp - 176#64) 176)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 176#64 ∧ sf.readReg64 .fp = s0.sp - 96#64 ∧
        sf.readReg64 .lr = nestedPl15.base + 52#64 ∧
        sf.readReg64 .x0 = s0.sp - 152#64 ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 length ∧ sf.readReg64 .x19 = output ∧
        heapU64FinishStable s0 sf)
        (nestedEncodeSaved (s0.sp - 176#64) s0)) := by
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 176 80 96,
      memRegion_split_sub s0.sp 96 8 88,
      memRegion_split_sub s0.sp 88 8 80,
      memRegion_split_sub s0.sp 80 8 72,
      memRegion_split_sub s0.sp 72 8 64,
      memRegion_split_sub s0.sp 64 8 56,
      memRegion_split_sub s0.sp 56 8 48,
      memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedEncodeSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
