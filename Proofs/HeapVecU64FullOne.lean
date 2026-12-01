module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FullByte
public import CaseStudies.AlloyRlp.Proofs.U64Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local wp_norm] byte_zext BitVec.or_zero fold_byte_nat heapU64_byte_rewiden u64_wide_1

/-- The actual successful scalar path with a full vector reaches the real
grow_one call setup, preserving the decoded value and exact cursor. -/
theorem heapVecU64_full_payload_one [RlpHeapPlaced] (s0 : State)
    (d0 : UInt8) (rest : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hcanonical : 128 ≤ d0.toNat)
    (hfull : length = capacity) (hcap : capacity < 2^64)
    (hb : (129 :: d0 :: rest).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: d0 :: rest).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 656#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (129 :: d0 :: rest).length ∗
        inputBytes p (129 :: d0 :: rest))
      (sepPost (fun sf =>
        sf.readReg64 .x25 = BitVec.ofNat 64 (bigEndian [d0]) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp (p + 2#64) data capacity length rest.length ∗
          inputBytes p (129 :: d0 :: rest))) := by
  have heqcap : BitVec.ofNat 64 length = BitVec.ofNat 64 capacity := by rw [hfull]
  have hfits : (BitVec.ofNat 64 (129 :: d0 :: rest).length).ule 1#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hrem : BitVec.ofNat 64 (129 :: d0 :: rest).length - 2#64 =
      BitVec.ofNat 64 rest.length := by simp only [List.length_cons]; bv_arith
  have hd0 : d0.toBitVec.toNat = d0.toNat := rfl
  have hsign : (BitVec.signExtend 32 d0.toBitVec).getLsbD 31 = true := by bv_bits
  simp only [Reg.x8, Reg.x22] at hx8 hx22
  by_cases hw : 8 < (129 :: d0 :: rest).length
  · have hrest : 7 ≤ rest.length := by simp only [List.length_cons] at hw; omega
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
                cases rest with
                | nil => simp at hrest
                | cons extra6 rest =>
                  have hwide : (BitVec.ofNat 64 (129 :: d0 :: extra0 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest).length).ule 8#64 = false := by
                    simp only [List.length_cons] at *; bv_arith
                  have hfitsActual : (BitVec.ofNat 64 (129 :: d0 :: extra0 :: extra1 :: extra2 :: extra3 :: extra4 :: extra5 :: extra6 :: rest).length).ule
                      (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = false := by
                    rw [show (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = 1#64 from by decide]
                    simp only [List.length_cons] at *; bv_arith
                  unfold heapU64LoopLocals heapU64ItemStable MallocngProcPreserved inputBytes
                  simp only [List.map_cons, pointsToBytesRO_cons]
                  simp only [show UInt8.toBitVec 129 = 129#8 from rfl]
                  wp_steps
                  wp_conv_pre => rw [scalar_ro8_frame]
                  wp_step
                  wp_steps
                  iterate 8 wp_u64_to_growth
                  simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
                  try simp only [u64_wide_1, byte_zext, BitVec.or_zero, fold_byte_nat]
                  wp_conv_pre => try simp only [u64_wide_1, byte_zext, BitVec.or_zero, fold_byte_nat]
                  wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
                    pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
                  wp_done
  · have hwide : (BitVec.ofNat 64 (129 :: d0 :: rest).length).ule 8#64 = true := by
      simp only [List.length_cons] at *; bv_arith
    have hfitsActual : (BitVec.ofNat 64 (129 :: d0 :: rest).length).ule
        (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = false := by
      rw [show (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = 1#64 from by decide]
      simp only [List.length_cons] at *; bv_arith
    unfold heapU64LoopLocals heapU64ItemStable MallocngProcPreserved inputBytes
    simp only [List.map_cons, pointsToBytesRO_cons]
    simp only [show UInt8.toBitVec 129 = 129#8 from rfl]
    wp_steps
    iterate 8 wp_u64_to_growth
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    try simp only [u64_wide_1, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_conv_pre => try simp only [u64_wide_1, byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_conv_pre => try simp only [pointsTo64RO_eq_pointsToBytesRO, unpack64_pack64,
      pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp]
    wp_done

end CaseStudies.AlloyRlp.Proofs
