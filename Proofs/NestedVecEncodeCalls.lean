module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLengthLoop
public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeHighStable (s0 sf : State) : Prop :=
  sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def nestedEncodePassStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    nestedEncodeHighStable s0 sf

@[simp, arm64_norm, wp_norm] theorem nestedEncode_output_marker_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 236#64 +
      (nestedPl15.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - nestedPl15.base - 236#64) =
        nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl15.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl15, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedEncode_output_malloc_call [RlpTierCHeapPlaced] :
    nestedPl15.base + 244#64 + (nestedPl15.ρ "malloc" - nestedPl15.base - 244#64) =
      nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl15.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl15, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Initialization of the encoder's first actual nested length pass. -/
theorem nestedVec_encode_length_begin [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 108#64) s0
      (((s0.sp + 32#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 length))
      (sepPost (fun sf =>
        sf.readReg64 .x25 = data ∧ sf.readReg64 .x8 = 0#64 ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x24 = data + BitVec.ofNat 64 (24 * length) ∧
        sf.readReg64 .x9 = 1#64 ∧ sf.readReg64 .x10 = 9#64 ∧ sf.readReg64 .x11 = data ∧
        nestedEncodePassStable s0 sf)
        (((s0.sp + 32#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  have hmul : (BitVec.ofNat 64 length) * 24#64 + data =
      data + BitVec.ofNat 64 (24 * length) := by bv_arith
  unfold nestedEncodePassStable nestedEncodeHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Exact enclosing-list size, signed overflow guard, real compiler marker,
and stock malloc request after the complete first length pass. -/
theorem nestedVec_encode_output_request [RlpTierCHeapPlaced] (s0 : State)
    (payload : Nat) (hpay : payload < 2^64)
    (hpos : 0 < headerLength ⟨true, payload⟩ + payload)
    (hb : headerLength ⟨true, payload⟩ + payload < 2^63)
    (hpc : s0.pc = nestedPl15.base + 184#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 22) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 =
          BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.readReg64 .lr = nestedPl15.base + 248#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = s0.readReg64 .x25 ∧ nestedEncodeHighStable s0 sf) emp) := by
  have hn : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpay]
  have hadd : BitVec.ofNat 64 (headerLength ⟨true, payload⟩) + BitVec.ofNat 64 payload =
      BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) := by bv_arith
  have hsign : (BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload)).getLsbD 63 = false := by
    bv_bits
  have hnz : BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ≠ 0#64 := by bv_arith
  simp only [Reg.x8] at hx8
  unfold nestedEncodeHighStable
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

/-- Empty copied inputs still request the real one-byte canonical list output. -/
theorem nestedVec_encode_output_empty_request [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64)
    (hpc : s0.pc = nestedPl15.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 22) s0
      (((s0.sp + 32#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x21 = 1#64 ∧
        sf.readReg64 .lr = nestedPl15.base + 248#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = 0#64 ∧
        sf.readReg64 .x24 = data ∧ sf.readReg64 .x25 = data ∧ nestedEncodeHighStable s0 sf)
        (((s0.sp + 32#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ 0#64))) := by
  unfold nestedEncodeHighStable
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
