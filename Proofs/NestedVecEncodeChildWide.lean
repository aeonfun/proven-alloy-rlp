module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildCalls
public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyOwned

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual long child-header prefix, REV/CLZ width, initialized-length
update and stock memcpy request. Both capacity guards are proved from fit. -/
theorem pure_nestedVec_encode_child_header_wide_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload capacity used : Nat) (hs : 56 ≤ payload)
    (hb : payload < 2^64) (hcap : capacity < 2^64)
    (hfit : used + headerLength ⟨true, payload⟩ ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 payload) :
    let k := 7 - payload.log2 / 8
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 19) s0
      (memRegion (data + BitVec.ofNat 64 used) 1 ∗ memRegion (s0.sp + 72#64) 8 ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used))
      (sepPost (fun sf => sf.readReg64 .x0 = data + BitVec.ofNat 64 (used + 1) ∧
        sf.readReg64 .x1 = s0.sp + 72#64 + BitVec.ofNat 64 k ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧
        sf.readReg64 .lr = nestedPl15.base + 848#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + 1) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 - k) ∧ sf.readReg64 .x25 = BitVec.ofNat 64 k ∧
        nestedEncodeChildHeaderStable s0 sf)
        (((data + BitVec.ofNat 64 used) ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
          ((s0.sp + 72#64) ↦₆₄ rev64 (BitVec.ofNat 64 payload)) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + 1)))) := by
  dsimp only
  let k := 7 - payload.log2 / 8
  have hv : (BitVec.ofNat 64 payload).toNat = payload := by bv_arith
  have hl : payload.log2 < 64 := (Nat.log2_lt (by omega)).2 hb
  have hk : k ≤ 7 := by dsimp only [k]; omega
  have hshift : (BitVec.ofNat 64 payload).clz >>> 3 = BitVec.ofNat 64 k := by
    simpa only [hv] using clz_bytes (BitVec.ofNat 64 payload) (by omega)
  have hlen : headerLength ⟨true, payload⟩ = 9 - k := by
    rw [headerLength_long true payload hs]; dsimp only [k]; omega
  have hwidth : 8#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 (8 - k) := by bv_arith
  have hcmp : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
  have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by rw [hlen] at hfit; bv_arith
  have hsafe : (BitVec.ofNat 64 capacity - (BitVec.ofNat 64 used + 1#64)).ult
      (BitVec.ofNat 64 (8 - k)) = false := by
    rw [hlen] at hfit; bv_arith
  have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (8 - k)) - 9#32)) =
        247#8 + BitVec.ofNat 8 (8 - k) := by bv_bits
  simp only [Reg.fp, Reg.x21, Reg.x22] at hfp hx21 hx22
  wp_conv_pre => simp only [memRegion_one, memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedEncodeChildHeaderStable nestedEncodeChildStable MallocngProcPreserved
  iterate 26 wp_step
  wp_done

/-- The actual long-header memcpy return and integer-payload-loop entry. -/
theorem pure_nestedVec_encode_child_header_wide_finish [RlpTierCHeapPlaced] (s0 : State)
    (used width : Nat)
    (hpc : s0.pc = nestedPl15.base + 848#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 (used + 1))
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 width) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 912#64) s0
      ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + 1))
      (sepPost (fun sf => sf.readReg64 .x21 = BitVec.ofNat 64 (used + 1 + width) ∧
        nestedEncodeChildHeaderStable s0 sf)
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + 1 + width))) := by
  have hadd : BitVec.ofNat 64 (used + 1) + BitVec.ofNat 64 width =
      BitVec.ofNat 64 (used + 1 + width) := by bv_arith
  simp only [Reg.fp, Reg.x21, Reg.x22] at hfp hx21 hx22
  unfold nestedEncodeChildHeaderStable nestedEncodeChildStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
