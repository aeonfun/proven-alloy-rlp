module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFullByte
public import CaseStudies.AlloyRlp.Proofs.U64Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

attribute [local wp_norm] byte_zext BitVec.or_zero fold_byte_nat heapU64_byte_rewiden u64_wide_2

/-- The actual successful scalar path with a full vector reaches the real
grow_one call setup, preserving the decoded value and exact cursor. -/
theorem tierCVecU64_append_full_payload_two [RlpTierCHeapPlaced] (s0 : State)
    (d0 d1 : UInt8) (rest : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (hcanonical : d0 ≠ 0)
    (hfull : length = capacity) (hcap : capacity < 2^64)
    (hb : (130 :: d0 :: d1 :: rest).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (130 :: d0 :: d1 :: rest).length) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 504#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (130 :: d0 :: d1 :: rest).length ∗
        inputBytes p (130 :: d0 :: d1 :: rest))
      (sepPost (fun sf =>
        sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian [d0, d1]) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ tierCU64AppendStable s0 sf)
        (tierCU64AppendLocals s0.sp vec (p + 3#64) data capacity length rest.length ∗
          inputBytes p (130 :: d0 :: d1 :: rest))) := by
  have heqcap : BitVec.ofNat 64 length = BitVec.ofNat 64 capacity := by rw [hfull]
  have hfits : (BitVec.ofNat 64 (130 :: d0 :: d1 :: rest).length).ule 2#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hrem : BitVec.ofNat 64 (130 :: d0 :: d1 :: rest).length - 3#64 =
      BitVec.ofNat 64 rest.length := by simp only [List.length_cons]; bv_arith
  have hd0 : d0.toBitVec.toNat = d0.toNat := rfl
  have hnz : BitVec.signExtend 32 d0.toBitVec ≠ 0#32 := by
    have hn : d0.toBitVec ≠ 0#8 := by
      intro he
      apply hcanonical
      exact UInt8.eq_iff_toBitVec_eq.mpr he
    bv_bits
  simp only [Reg.x2, Reg.x8, Reg.x22] at hx2 hx8
  by_cases hw : 8 < (130 :: d0 :: d1 :: rest).length
  · have hrest : 6 ≤ rest.length := by simp only [List.length_cons] at hw; omega
    cases rest with
    | nil => simp at hrest
    | cons extra0 rest =>
      cases rest with
      | nil => simp at hrest
      | cons extra1 rest =>
        cases rest with
        | nil => simp at hrest
        | cons extra2 rest =>
          cases rest with
          | nil => simp at hrest
          | cons extra3 rest =>
            cases rest with
            | nil => simp at hrest
            | cons extra4 rest =>
              cases rest with
              | nil => simp at hrest
              | cons extra5 rest =>
                have hwide : (BitVec.ofNat 64 (130 :: d0 :: d1 :: extra0 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest).length).ule 8#64 = false := by
                  simp only [List.length_cons] at *; bv_arith
                have hfitsActual : (BitVec.ofNat 64 (130 :: d0 :: d1 :: extra0 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: rest).length).ule
                    (BitVec.zeroExtend 64 (UInt8.toBitVec 130) &&& 127#64) = false := by
                  rw [show (BitVec.zeroExtend 64 (UInt8.toBitVec 130) &&& 127#64) = 2#64 from by decide]
                  simp only [List.length_cons] at *; bv_arith
                unfold tierCU64AppendLocals tierCU64AppendStable MallocngProcPreserved inputBytes
                simp only [List.map_cons, pointsToBytesRO_cons]
                simp only [show UInt8.toBitVec 130 = 130#8 from rfl]
                wp_steps
                wp_conv_pre => rw [scalar_ro8_frame]
                wp_step
                wp_steps
                iterate 8 wp_append_to_target
                simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
                try simp only [u64_wide_2, byte_zext, BitVec.or_zero, fold_byte_nat]
                wp_conv_pre => try simp only [u64_wide_2, byte_zext, BitVec.or_zero, fold_byte_nat]
                wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
                  pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
                wp_done
  · have hwide : (BitVec.ofNat 64 (130 :: d0 :: d1 :: rest).length).ule 8#64 = true := by
      simp only [List.length_cons] at *; bv_arith
    have hfitsActual : (BitVec.ofNat 64 (130 :: d0 :: d1 :: rest).length).ule
        (BitVec.zeroExtend 64 (UInt8.toBitVec 130) &&& 127#64) = false := by
      rw [show (BitVec.zeroExtend 64 (UInt8.toBitVec 130) &&& 127#64) = 2#64 from by decide]
      simp only [List.length_cons] at *; bv_arith
    unfold tierCU64AppendLocals tierCU64AppendStable MallocngProcPreserved inputBytes
    simp only [List.map_cons, pointsToBytesRO_cons]
    simp only [show UInt8.toBitVec 130 = 130#8 from rfl]
    wp_steps
    iterate 8 wp_append_to_target
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    try simp only [u64_wide_2, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_conv_pre => try simp only [u64_wide_2, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
      pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    wp_done

end CaseStudies.AlloyRlp.Proofs
