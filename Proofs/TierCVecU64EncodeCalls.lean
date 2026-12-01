module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeLength

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem wordEncode_copy_memcpy_call [RlpTierCHeapPlaced] :
    nestedPl14.base + 116#64 + (nestedPl14.ρ "memcpy" - nestedPl14.base - 116#64) =
      nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : nestedPl14.ρ "memcpy" = nestedMpl.base 19 := by
    simp [nestedPl14, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- After actual copy malloc succeeds, the encoder requests exactly the real
borrowed-word memcpy, preserving the pending output record and word count. -/
theorem tierCVecU64_encode_copy_request [RlpTierCHeapPlaced] (s0 : State)
    (input data : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 88#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * length))
    (hx23 : s0.readReg64 .x23 = input) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 19) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 * length) ∧
        sf.readReg64 .lr = nestedPl14.base + 120#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x20 = data ∧ sf.readReg64 .x21 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 * length) ∧ sf.readReg64 .x23 = input ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 length ∧ wordEncodeHighStable s0 sf) emp) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x21, Reg.x22, Reg.x23] at hx0 hx21 hx22 hx23
  unfold wordEncodeHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Actual initialization of the first encoder length pass after memcpy. -/
theorem tierCVecU64_encode_length_enter [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (length : Nat)
    (hpc : s0.pc = nestedPl14.base + 120#64) (hrun : s0.status = .Running)
    (hx20 : s0.readReg64 .x20 = data)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * length)) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 136#64) s0 emp
      (sepPost (fun sf => sf.readReg64 .x8 = 0#64 ∧ sf.readReg64 .x9 = 9#64 ∧
        sf.readReg64 .x10 = data ∧ sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * length) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 * length) ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = data ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        wordEncodeHighStable s0 sf) emp) := by
  simp only [Reg.x20, Reg.x22] at hx20 hx22
  unfold wordEncodeHighStable MallocngProcPreserved
  wp_steps
  wp_done

/-- From the exact first-pass payload length to the real stock output malloc.
The enclosing-list length and signed capacity guard use reviewed bounds;
the real compiler marker executes before the exact output-size request. -/
theorem tierCVecU64_encode_output_request [RlpTierCHeapPlaced] (s0 : State)
    (payload : Nat) (hpay : payload < 2^64)
    (hpos : 0 < headerLength ⟨true, payload⟩ + payload)
    (hb : headerLength ⟨true, payload⟩ + payload < 2^63)
    (hpc : s0.pc = nestedPl14.base + 168#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 =
          BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.readReg64 .lr = nestedPl14.base + 240#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ wordEncodeHighStable s0 sf) emp) := by
  have hn : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpay]
  have hadd : BitVec.ofNat 64 (headerLength ⟨true, payload⟩) + BitVec.ofNat 64 payload =
      BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) := by bv_arith
  have hsign : (BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload)).msb = false := by
    bv_bits
  have hpl : ConditionHolds .PL (addsPState64 (BitVec.ofNat 64 (headerLength ⟨true, payload⟩))
      (BitVec.ofNat 64 payload)) = true := by
    rw [conditionHolds_pl_addsPState64, hadd]
    simp only [hsign, Bool.not_false]
  have hnz : BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ≠ 0#64 := by bv_arith
  simp only [Reg.x8] at hx8
  unfold wordEncodeHighStable
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
