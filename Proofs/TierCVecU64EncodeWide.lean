module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem wordEncode_memcpy_address [RlpTierCHeapPlaced] :
    nestedPl14.ρ "memcpy" = nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  simp [nestedPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem wordEncode_memcpy_target [RlpTierCHeapPlaced] (off : BitVec 64) :
    nestedPl14.base + off + (nestedMpl.base 19 - nestedPl14.base - off) = nestedMpl.base 19 := by
  bv_arith

/-- Every long integer width reaches the actual stock payload memcpy without
vector growth when the canonical item fits. This proves the real REV/CLZ,
prefix store, initialized-length update and exact source/destination/size.
The payload memcpy itself is composed separately. -/
theorem pure_tierCVecU64_encode_item_wide_request [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (p data : BitVec 64) (capacity used : Nat)
    (hs : 128 ≤ v.toNat) (hcap : capacity < 2^64)
    (hfit : used + u64Length v.toNat ≤ capacity)
    (hpc : s0.pc = nestedPl14.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 used)
    (hx26 : s0.readReg64 .x26 = 8#64) (hx27 : s0.readReg64 .x27 = s0.sp + 40#64)
    (hx28 : s0.readReg64 .x28 = p) :
    let k := 7 - v.toNat.log2 / 8
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 19) s0
      ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        memRegion (s0.sp + 40#64) 8 ∗ memRegion (data + BitVec.ofNat 64 used) 1)
      (sepPost (fun sf => sf.readReg64 .x0 = data + BitVec.ofNat 64 (used + 1) ∧
        sf.readReg64 .x1 = s0.sp + 40#64 + BitVec.ofNat 64 k ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧
        sf.readReg64 .lr = nestedPl14.base + 808#64 ∧
        sf.readReg64 .x28 = p + 8#64 ∧ sf.readReg64 .x21 = BitVec.ofNat 64 (8 - k) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (used + 1) ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 k ∧ wordEncodeItemStable s0 sf)
        ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
          ((s0.sp + 40#64) ↦₆₄ rev64 v) ∗
          ((data + BitVec.ofNat 64 used) ↦₈ (128#8 + BitVec.ofNat 8 (8 - k))))) := by
  dsimp only
  let k := 7 - v.toNat.log2 / 8
  have hz : v ≠ 0#64 := by bv_arith
  have hlog : v.toNat.log2 < 64 := (Nat.log2_lt (by omega)).2 v.isLt
  have hk : k ≤ 7 := by dsimp only [k]; omega
  have hshift : v.clz >>> 3 = BitVec.ofNat 64 k := clz_bytes v (by omega)
  have hlen : u64Length v.toNat = 9 - k := by
    rw [u64Length_long v hs]
    dsimp only [k]
    omega
  have hwidth : 8#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 (8 - k) := by bv_arith
  have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
  have hcmp : (128#64).ule v = true := by bv_arith
  have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by rw [hlen] at hfit; bv_arith
  have hsafe : (BitVec.ofNat 64 capacity - BitVec.ofNat 64 (used + 1)).ult
      (BitVec.ofNat 64 (8 - k)) = false := by rw [hlen] at hfit; bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (8 - k))) ||| 4294967168#64) =
        128#8 + BitVec.ofNat 8 (8 - k) := by bv_bits
  simp only [Reg.fp, Reg.x22, Reg.x26, Reg.x27, Reg.x28] at hfp hx22 hx26 hx27 hx28
  wp_conv_pre => simp only [memRegion_eight, memRegion_one,
    sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro scratch
  apply SepWP.exists_elim
  intro old
  unfold wordEncodeItemStable MallocngProcPreserved
  wp_steps
  wp_done

/-- After the real payload memcpy, the item advances by exactly its payload
width, commits the initialized length and either returns to the item loop or
enters the success-record path. -/
theorem pure_tierCVecU64_encode_item_wide_finish [RlpTierCHeapPlaced] (s0 : State)
    (next endPtr : BitVec 64) (used width : Nat) (last : Bool)
    (hlast : (next == endPtr) = last)
    (hpc : s0.pc = nestedPl14.base + 808#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 width)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 used)
    (hx23 : s0.readReg64 .x23 = endPtr) (hx28 : s0.readReg64 .x28 = next) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none))
      (nestedPl14.base + (if last then 360#64 else 624#64)) s0
      ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 used)
      (sepPost (fun sf => sf.readReg64 .x28 = next ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (used + width) ∧ wordEncodeItemStable s0 sf)
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + width))) := by
  have hadd : BitVec.ofNat 64 used + BitVec.ofNat 64 width = BitVec.ofNat 64 (used + width) := by bv_arith
  simp only [Reg.x21, Reg.x22, Reg.x23, Reg.x28] at hx21 hx22 hx23 hx28
  unfold wordEncodeItemStable MallocngProcPreserved
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals wp_steps; wp_done

end CaseStudies.AlloyRlp.Proofs
