module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Push

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapU64_byte_rewiden (b : UInt8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 b.toNat)) =
      BitVec.ofNat 64 b.toNat := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  bv_arith

theorem heapU64_inline_one_model (first : UInt8) (rest : List UInt8)
    (hp : 0 < first.toNat ∧ first.toNat ≤ 128) :
    decodeUInt 8 (first :: rest) =
      .ok ((if first.toNat = 128 then 0 else first.toNat), 1) := by
  by_cases hz : first.toNat = 128
  · have he : first = 128 := UInt8.toNat_inj.mp hz
    subst first
    simp [decodeUInt, decodeBytes, decodeHeader, explicitHeader, bigEndian,
      Except.mapError, Except.bind, Bind.bind]
  · have hlit : first.toNat < 128 := by omega
    have hne : first ≠ 0 := by intro he; subst first; simp at hp
    simp [decodeUInt, decodeBytes, decodeHeader, hlit, hne, hz, bigEndian,
      Except.mapError, Except.bind, Bind.bind]

/-- The actual one-byte canonical paths, including the integer zero encoding,
reach the common store cutpoint without calling the allocator. -/
theorem heapVecU64_inline_one [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (rest : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hp : 0 < first.toNat ∧ first.toNat ≤ 128)
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: rest).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: rest).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 400#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: rest).length ∗
        inputBytes p (first :: rest))
      (sepPost (fun sf =>
        sf.readReg64 .x25 = BitVec.ofNat 64 (if first.toNat = 128 then 0 else first.toNat) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp (p + 1#64) data capacity length rest.length ∗
          inputBytes p (first :: rest))) := by
  have hnecap : BitVec.ofNat 64 length ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: rest).length - 1#64 =
      BitVec.ofNat 64 rest.length := by simp only [List.length_cons]; bv_arith
  simp only [Reg.x8, Reg.x22] at hx8 hx22
  by_cases hz : first.toNat = 128
  · have he : first = 128 := UInt8.toNat_inj.mp hz
    subst first
    unfold heapU64LoopLocals heapU64ItemStable MallocngProcPreserved inputBytes
    simp only [List.map_cons, pointsToBytesRO_cons, show (128 : UInt8).toNat = 128 from rfl, ite_true]
    wp_steps
    wp_done
  · have hlit : first.toNat < 128 := by omega
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
    have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
        BitVec.ofNat 64 first.toNat := by bv_bits
    have hnz : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) ≠ 0#32 := by bv_arith
    unfold heapU64LoopLocals heapU64ItemStable MallocngProcPreserved inputBytes
    simp only [List.map_cons, pointsToBytesRO_cons, hz, ite_false]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
