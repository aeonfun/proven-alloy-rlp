module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapBytesLongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

set_option hygiene false in
macro "heap_bytes_long_enter " field:term "," width:term : tactic =>
  `(tactic| (
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by
      left; simp only [List.length_cons, List.length_nil] at hprefix; omega
    have hwidthNat : heapLongWidth first = $width := by
      simp only [List.length_cons, List.length_nil] at hprefix
      simp [heapLongWidth, hprefix]
    let rest : List UInt8 := $field ++ (payload ++ suffix)
    heap_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hn : d0 ≠ 0 := by simpa using hzero
      have hnn : d0.toNat ≠ 0 := fun he => hn (UInt8.toNat_inj.mp he)
      bv_arith
    have hpayloadBound : payload.length < 2^64 := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at hb
      omega
    have hpayloadNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpayloadBound]
    have hsmall : (BitVec.ofNat 64 (bigEndian $field)).ule 55#64 = false := by
      rw [← hsize]; bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width)) = true := by
      rw [← hsize]
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hstring : (BitVec.zeroExtend 64 first.toBitVec).ult 248#64 = true := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_arith
    have hrem : BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width) -
        BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil]
      bv_arith
    have hwireSize := hsize.symm
    clear hsize
    unfold inputBytes heapBytesEntryRegs heapBytesSavedRegs MallocngProcPreserved
    simp only [rest, List.append_cons, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    simp only [rest, List.cons_append, List.nil_append] at *
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (first | wp_done | (wp_step; wp_steps))
    all_goals
      try rw [← byte_zext d0]
      try simp only [pair_length]
      try simp only [pair_length, byte_zext, BitVec.or_zero, fold_byte_nat]
      try simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
        at hwireSize hsmall hbody
      try simp only [hwireSize]
      wp_steps
      repeat' (first | wp_done | (wp_step; wp_steps))))


/-- Every canonical nonempty long string reaches the actual malloc marker.
The payload is arbitrary binary data and the suffix is unrestricted. -/
theorem heapBytes_long_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out : BitVec 64)
    (hwidth : 1 ≤ field.length ∧ field.length ≤ 8)
    (hprefix : first.toNat = 183 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = heapPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 =
      BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) (heapPl9.base + 60#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128)
      (sepPost (fun sf => heapBytesEntryRegs s0 sf out (p + BitVec.ofNat 64 (1 + field.length))
        (first :: (field ++ (payload ++ suffix))).length payload.length suffix.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          memRegion (s0.sp - 128#64) 64 ∗ heapBytesSavedRegs (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hwidth
  · heap_bytes_long_enter [d0], 1
  · heap_bytes_long_enter [d0, d1], 2
  · heap_bytes_long_enter [d0, d1, d2], 3
  · heap_bytes_long_enter [d0, d1, d2, d3], 4
  · heap_bytes_long_enter [d0, d1, d2, d3, d4], 5
  · heap_bytes_long_enter [d0, d1, d2, d3, d4, d5], 6
  · heap_bytes_long_enter [d0, d1, d2, d3, d4, d5, d6], 7
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hwidth
      omega
    subst tail
    heap_bytes_long_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8


end CaseStudies.AlloyRlp.Proofs
