module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodePure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def wordEncodeItemStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Actual non-growing zero and one-byte integer encoding paths. The fit
condition is an internal loop invariant, not a public input restriction.
The original word, exact RawVec fields and all pending result/cleanup state
remain owned, while the initialized output length advances by one. -/
theorem pure_tierCVecU64_encode_item_short [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (p endPtr data : BitVec 64) (capacity used : Nat) (last : Bool)
    (hs : v.toNat < 128) (hcap : capacity < 2^64) (hfit : used + 1 ≤ capacity)
    (hlast : (p + 8#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl14.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 used)
    (hx23 : s0.readReg64 .x23 = endPtr) (hx25 : s0.readReg64 .x25 = 128#64)
    (hx28 : s0.readReg64 .x28 = p) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none))
      (nestedPl14.base + (if last then 360#64 else 624#64)) s0
      ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        memRegion (data + BitVec.ofNat 64 used) 1)
      (sepPost (fun sf => sf.readReg64 .x28 = p + 8#64 ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (used + 1) ∧ wordEncodeItemStable s0 sf)
        ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeU64 v.toNat).map UInt8.toBitVec))) := by
  have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
  have hcmp : (128#64).ule v = false := by bv_arith
  simp only [Reg.x22, Reg.x23, Reg.x25, Reg.x28] at hx22 hx23 hx25 hx28
  wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro old
  unfold wordEncodeItemStable MallocngProcPreserved
  by_cases hz : v = 0#64
  · subst v
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, encodeU64_short 0 (by decide), ↓reduceIte, List.map_cons, List.map_nil,
      show (128 : UInt8).toBitVec = 128#8 from rfl]
    cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
    all_goals wp_steps; wp_done
  · have hv : v.toNat ≠ 0 := by bv_arith
    simp only [encodeU64_short _ hs, hv, ↓reduceIte, List.map_cons, List.map_nil, encode_byte_ofNat]
    cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
    all_goals wp_steps; wp_done

end CaseStudies.AlloyRlp.Proofs
