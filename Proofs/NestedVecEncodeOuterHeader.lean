module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeSecondComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeOuterHeaderStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

@[simp, arm64_norm, wp_norm] theorem nestedEncode_outer_memcpy_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 556#64 + (nestedPl15.ρ "memcpy" - nestedPl15.base - 556#64) =
      nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : nestedPl15.ρ "memcpy" = nestedMpl.base 19 := by
    simp [nestedPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual outer-header selection after the complete second length pass. -/
theorem pure_nestedVec_encode_outer_header_select [RlpTierCHeapPlaced] (s0 : State)
    (payload : Nat) (hb : payload < 2^64)
    (hpc : s0.pc = nestedPl15.base + 412#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if payload < 56 then 420#64 else 464#64)) s0 emp
      (sepPost (fun sf =>
        (∀ r, sf.readReg64 r = s0.readReg64 r) ∧ sf.sp = s0.sp ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x8] at hx8
  by_cases hs : payload < 56
  · have hc : (56#64).ule (BitVec.ofNat 64 payload) = false := by bv_arith
    simp only [hs, ↓reduceIte]
    unfold MallocngProcPreserved
    wp_steps
    wp_done
  · have hc : (56#64).ule (BitVec.ofNat 64 payload) = true := by bv_arith
    simp only [hs, ↓reduceIte]
    unfold MallocngProcPreserved
    wp_steps
    wp_done

/-- Real short enclosing-list header, saved outer-copy pointer, and either
item-loop initialization or empty-output completion. Exact capacity excludes
the compiler's growth branch. -/
theorem pure_nestedVec_encode_outer_header_short [RlpTierCHeapPlaced] (s0 : State)
    (data copy : BitVec 64) (payload capacity length : Nat)
    (hs : payload < 56) (hcap : capacity < 2^64) (hfit : 0 < capacity) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length) (hx25 : s0.readReg64 .x25 = copy) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if length = 0 then 1068#64 else 624#64)) s0
      (memRegion data (headerLength ⟨true, payload⟩) ∗ memRegion (s0.sp + 16#64) 8 ∗
        ((s0.sp + 64#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x21 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩) ∧
        (length ≠ 0 → sf.readReg64 .x19 = copy ∧ sf.readReg64 .x26 = 1#64 ∧
          sf.readReg64 .x27 = 129#64) ∧ nestedEncodeOuterHeaderStable s0 sf)
        (pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (headerLength ⟨true, payload⟩)))) := by
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 payload)) ||| 4294967232#64) =
        (UInt8.ofNat (192 + payload)).toBitVec := by rw [encode_byte_ofNat]; bv_bits
  simp only [Reg.fp, Reg.x0, Reg.x8, Reg.x21, Reg.x23, Reg.x25] at hfp hx0 hx8 hx21 hx23 hx25
  rw [headerLength_short true payload hs]
  wp_conv_pre => simp only [memRegion_one, memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedEncodeOuterHeaderStable MallocngProcPreserved
  by_cases hz : length = 0
  · subst length
    simp only [ne_eq, not_true_eq_false, false_implies, ↓reduceIte]
    wp_steps
    simp only [encodeHeader, hs, ↓reduceIte, List.map_cons, List.map_nil,
      pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
    wp_done
  · have hlnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
    simp only [hz, ne_eq, not_false_eq_true, true_implies, ↓reduceIte]
    wp_steps
    simp only [encodeHeader, hs, ↓reduceIte, List.map_cons, List.map_nil,
      pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
    wp_done

/-- Real enclosing long-list-header prefix and stock length-byte memcpy
request. Every width and both exact-capacity guards are proved. -/
theorem pure_nestedVec_encode_outer_header_wide_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload capacity : Nat) (hs : 56 ≤ payload)
    (hb : payload < 2^64) (hcap : capacity < 2^64)
    (hfit : headerLength ⟨true, payload⟩ ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 464#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity) :
    let k := 7 - payload.log2 / 8
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 19) s0
      (memRegion data 1 ∗ memRegion (s0.sp + 72#64) 8 ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x0 = data + 1#64 ∧
        sf.readReg64 .x1 = s0.sp + 72#64 + BitVec.ofNat 64 k ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧
        sf.readReg64 .lr = nestedPl15.base + 560#64 ∧
        sf.readReg64 .x21 = 1#64 ∧ sf.readReg64 .x22 = BitVec.ofNat 64 (8 - k) ∧
        nestedEncodeOuterHeaderStable s0 sf)
        ((data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
          ((s0.sp + 72#64) ↦₆₄ rev64 (BitVec.ofNat 64 payload)) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ 1#64))) := by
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
  have hnz : BitVec.ofNat 64 capacity ≠ 0#64 := by rw [hlen] at hfit; bv_arith
  have hsafe : (BitVec.ofNat 64 capacity - 1#64).ult (BitVec.ofNat 64 (8 - k)) = false := by
    rw [hlen] at hfit; bv_arith
  have hprefix : BitVec.zeroExtend 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (8 - k)) - 9#32)) =
        247#8 + BitVec.ofNat 8 (8 - k) := by bv_bits
  simp only [Reg.fp, Reg.x0, Reg.x8, Reg.x21] at hfp hx0 hx8 hx21
  wp_conv_pre => simp only [memRegion_one, memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedEncodeOuterHeaderStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Actual long-header memcpy return, original copy-pointer save and item
loop initialization. The empty branch is also verified directly. -/
theorem pure_nestedVec_encode_outer_header_wide_finish [RlpTierCHeapPlaced] (s0 : State)
    (copy : BitVec 64) (width length : Nat) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 560#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx21 : s0.readReg64 .x21 = 1#64) (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 width)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length) (hx25 : s0.readReg64 .x25 = copy) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if length = 0 then 1068#64 else 624#64)) s0
      (((s0.sp + 64#64) ↦₆₄ 1#64) ∗ memRegion (s0.sp + 16#64) 8)
      (sepPost (fun sf => sf.readReg64 .x21 = BitVec.ofNat 64 (1 + width) ∧
        (length ≠ 0 → sf.readReg64 .x19 = copy ∧ sf.readReg64 .x26 = 1#64 ∧
          sf.readReg64 .x27 = 129#64) ∧ nestedEncodeOuterHeaderStable s0 sf)
        (((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (1 + width)) ∗ ((s0.sp + 16#64) ↦₆₄ copy))) := by
  have hadd : 1#64 + BitVec.ofNat 64 width = BitVec.ofNat 64 (1 + width) := by bv_arith
  simp only [Reg.fp, Reg.x21, Reg.x22, Reg.x23, Reg.x25] at hfp hx21 hx22 hx23 hx25
  wp_conv_pre => simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro old
  unfold nestedEncodeOuterHeaderStable MallocngProcPreserved
  by_cases hz : length = 0
  · subst length
    simp only [ne_eq, not_true_eq_false, false_implies, ↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
    simp only [hz, ne_eq, not_false_eq_true, true_implies, ↓reduceIte]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
