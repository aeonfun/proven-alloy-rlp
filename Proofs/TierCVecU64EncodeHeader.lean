module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeSecond

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The pending result, owned copy and end pointer survive header encoding. -/
def wordEncodeHeaderStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
    MallocngProcPreserved s0 sf

theorem wordEncodeHeaderStable_trans {s0 sm sf : State}
    (hm : wordEncodeHeaderStable s0 sm) (hf : wordEncodeHeaderStable sm sf) :
    wordEncodeHeaderStable s0 sf := by
  unfold wordEncodeHeaderStable MallocngProcPreserved at *
  simp_all

/-- Actual short-list header store and item-loop initialization. Exact output
capacity excludes the RawVec growth branch; all payloads below 56 are covered. -/
theorem pure_tierCVecU64_encode_header_short [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload : Nat) (hs : payload < 56)
    (hpc : s0.pc = nestedPl14.base + 304#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = 0#64)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 payload) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 624#64) s0
      (memRegion data (headerLength ⟨true, payload⟩) ∗
        ((s0.sp + 32#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x22 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩) ∧
        sf.readReg64 .x25 = 128#64 ∧ sf.readReg64 .x26 = 8#64 ∧
        sf.readReg64 .x27 = s0.sp + 40#64 ∧ sf.readReg64 .x28 = s0.readReg64 .x20 ∧
        wordEncodeHeaderStable s0 sf)
        (pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (headerLength ⟨true, payload⟩)))) := by
  have hcmp : (56#64).ule (BitVec.ofNat 64 payload) = false := by bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 payload)) ||| 4294967232#64) =
        (UInt8.ofNat (192 + payload)).toBitVec := by rw [encode_byte_ofNat]; bv_bits
  simp only [Reg.fp, Reg.x0, Reg.x8, Reg.x9] at hfp hx0 hx8 hx9
  rw [headerLength_short true payload hs]
  wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro old
  unfold wordEncodeHeaderStable MallocngProcPreserved
  wp_steps
  simp only [encodeHeader, hs, ↓reduceIte, List.map_cons, List.map_nil,
    pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
  wp_done

/-- Actual long-list header prefix, REV/CLZ width computation and payload
memcpy request. Exact capacity excludes both real growth branches. -/
theorem pure_tierCVecU64_encode_header_wide_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload capacity : Nat) (hs : 56 ≤ payload)
    (hb : payload < 2^64) (hcap : capacity < 2^64)
    (hfit : headerLength ⟨true, payload⟩ ≤ capacity)
    (hpc : s0.pc = nestedPl14.base + 304#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = 0#64)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 payload) :
    let k := 7 - payload.log2 / 8
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 19) s0
      (memRegion data 1 ∗ memRegion (s0.sp + 40#64) 8 ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
        ((s0.sp + 32#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x0 = data + 1#64 ∧
        sf.readReg64 .x1 = s0.sp + 40#64 + BitVec.ofNat 64 k ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧
        sf.readReg64 .lr = nestedPl14.base + 572#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (8 - k) ∧ sf.readReg64 .x25 = 1#64 ∧
        wordEncodeHeaderStable s0 sf)
        ((data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
          ((s0.sp + 40#64) ↦₆₄ rev64 (BitVec.ofNat 64 payload)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ 1#64))) := by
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
  have hsafe : (BitVec.ofNat 64 capacity - 1#64).ult (BitVec.ofNat 64 (8 - k)) = false := by
    rw [hlen] at hfit; bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (8 - k)) - 9#32)) =
        247#8 + BitVec.ofNat 8 (8 - k) := by bv_bits
  simp only [Reg.fp, Reg.x0, Reg.x8, Reg.x9] at hfp hx0 hx8 hx9
  wp_conv_pre => simp only [memRegion_one, memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold wordEncodeHeaderStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Real long-header memcpy return and common item-loop initialization. -/
theorem pure_tierCVecU64_encode_header_wide_finish [RlpTierCHeapPlaced] (s0 : State)
    (width : Nat)
    (hpc : s0.pc = nestedPl14.base + 572#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 width)
    (hx25 : s0.readReg64 .x25 = 1#64) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 624#64) s0
      ((s0.sp + 32#64) ↦₆₄ 1#64)
      (sepPost (fun sf => sf.readReg64 .x22 = BitVec.ofNat 64 (1 + width) ∧
        sf.readReg64 .x25 = 128#64 ∧ sf.readReg64 .x26 = 8#64 ∧
        sf.readReg64 .x27 = s0.sp + 40#64 ∧ sf.readReg64 .x28 = s0.readReg64 .x20 ∧
        wordEncodeHeaderStable s0 sf)
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (1 + width))) := by
  have hadd : 1#64 + BitVec.ofNat 64 width = BitVec.ofNat 64 (1 + width) := by bv_arith
  simp only [Reg.fp, Reg.x21, Reg.x25] at hfp hx21 hx25
  unfold wordEncodeHeaderStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
