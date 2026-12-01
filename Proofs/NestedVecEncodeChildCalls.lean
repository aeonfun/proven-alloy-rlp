module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildLength

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeChildStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def nestedEncodeChildHeaderStable (s0 sf : State) : Prop :=
  sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    nestedEncodeChildStable s0 sf

theorem nestedEncodeChildStable_trans {s0 sm sf : State}
    (hm : nestedEncodeChildStable s0 sm) (hf : nestedEncodeChildStable sm sf) :
    nestedEncodeChildStable s0 sf := by
  unfold nestedEncodeChildStable MallocngProcPreserved at *
  simp_all

@[simp, arm64_norm, wp_norm] theorem nestedEncode_child_memcpy_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 844#64 + (nestedPl15.ρ "memcpy" - nestedPl15.base - 844#64) =
      nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : nestedPl15.ρ "memcpy" = nestedMpl.base 19 := by
    simp [nestedPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual per-child descriptor loads and third byte-length-loop entry. -/
theorem pure_nestedVec_encode_child_enter [RlpTierCHeapPlaced] (s0 : State)
    (record p : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 624#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = record) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 648#64) s0
      (((record + 8#64) ↦₆₄ p) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))
      (sepPost (fun sf => sf.readReg64 .x20 = p ∧ sf.readReg64 .x28 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 length ∧ sf.readReg64 .x9 = p ∧
        sf.readReg64 .x22 = 0#64 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        nestedEncodeChildStable s0 sf)
        (((record + 8#64) ↦₆₄ p) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x19] at hx19
  unfold nestedEncodeChildStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Empty-child output is exactly c0; no child data pointer is read. -/
theorem pure_nestedVec_encode_child_empty [RlpTierCHeapPlaced] (s0 : State)
    (record data : BitVec 64) (capacity used : Nat)
    (hcap : capacity < 2^64) (hfit : used + 1 ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = record) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 612#64) s0
      (((record + 16#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (data + BitVec.ofNat 64 used) 1)
      (sepPost (fun sf => sf.readReg64 .x21 = BitVec.ofNat 64 (used + 1) ∧
        nestedEncodeChildStable s0 sf)
        (((record + 16#64) ↦₆₄ 0#64) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
          ((data + BitVec.ofNat 64 used) ↦₈ 192#8))) := by
  have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
  simp only [Reg.fp, Reg.x19, Reg.x21] at hfp hx19 hx21
  wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro old
  unfold nestedEncodeChildStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Actual short child-list header followed by integer-payload-loop entry. -/
theorem pure_nestedVec_encode_child_header_short [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload capacity used : Nat) (hs : payload < 56)
    (hcap : capacity < 2^64) (hfit : used + 1 ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 payload) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 912#64) s0
      (memRegion (data + BitVec.ofNat 64 used) (headerLength ⟨true, payload⟩) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used))
      (sepPost (fun sf =>
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + headerLength ⟨true, payload⟩) ∧
        nestedEncodeChildHeaderStable s0 sf)
        (pointsToBytes (data + BitVec.ofNat 64 used) ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + headerLength ⟨true, payload⟩)))) := by
  have hcmp : (56#64).ule (BitVec.ofNat 64 payload) = false := by bv_arith
  have hnotfull : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hadd : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 payload)) ||| 4294967232#64) =
        (UInt8.ofNat (192 + payload)).toBitVec := by rw [encode_byte_ofNat]; bv_bits
  simp only [Reg.fp, Reg.x21, Reg.x22] at hfp hx21 hx22
  rw [headerLength_short true payload hs]
  wp_conv_pre => simp only [memRegion_one, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro old
  unfold nestedEncodeChildHeaderStable nestedEncodeChildStable MallocngProcPreserved
  wp_steps
  simp only [encodeHeader, hs, ↓reduceIte, List.map_cons, List.map_nil,
    pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
  wp_done

end CaseStudies.AlloyRlp.Proofs
