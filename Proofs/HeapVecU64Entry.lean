module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderOnly

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- State established by the real header parser before the first item. No
allocator has run: raw parts are the empty Vec and the saved frame is exact. -/
def heapU64LoopLocals (sp cursor data : BitVec 64) (capacity length remaining : Nat) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
    ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    ((sp + 24#64) ↦₆₄ cursor) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining)

def heapU64SavedRegs (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 64#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 72#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x25) ∗ memRegion (sp + 88#64) 8 ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x24) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 120#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 128#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 136#64) ↦₆₄ entry.readReg64 .x19)

def heapU64EntryRegs (entry sf : State) (out : BitVec 64)
    (total remaining suffix : Nat) : Prop :=
  sf.sp = entry.sp - 144#64 ∧ sf.readReg64 .fp = entry.sp - 80#64 ∧
    sf.readReg64 .x1 = BitVec.ofNat 64 total ∧ sf.readReg64 .x2 = out ∧
    sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
    sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = 1#64 ∧
    sf.readReg64 .x21 = BitVec.ofNat 64 suffix ∧
    sf.readReg64 .x22 = 0#64 ∧ sf.readReg64 .x23 = BitVec.ofNat 64 total ∧
    sf.readReg64 .x24 = 8#64 ∧
    sf.readReg64 .x25 = entry.readReg64 .x25 ∧
    sf.readReg64 .x26 = entry.readReg64 .x26 ∧
    sf.readReg64 .x27 = entry.readReg64 .x27 ∧
    sf.readReg64 .x28 = entry.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs entry ∧
    MallocngProcPreserved entry sf

/-- Canonical nonempty short-list header, arbitrary payload and outside suffix.
This is an entry cutpoint, not a premise that the items decode successfully. -/
theorem heapVecU64_shortList_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (p out : BitVec 64)
    (hp : first.toNat = 192 + payload.length)
    (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = heapPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (first :: (payload ++ suffix)).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 420#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ memRegion (s0.sp - 144#64) 144)
      (sepPost (fun sf => heapU64EntryRegs s0 sf out
        (first :: (payload ++ suffix)).length payload.length suffix.length)
        (inputBytes p (first :: (payload ++ suffix)) ∗
          heapU64LoopLocals (s0.sp - 144#64) (p + 1#64) 8#64 0 0 payload.length ∗
          memRegion (s0.sp - 104#64) 24 ∗ heapU64SavedRegs (s0.sp - 144#64) s0)) := by
  have hpos : 0 < payload.length := by cases payload <;> simp_all
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hnonzero : BitVec.ofNat 64 (first :: (payload ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by
    bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&&
        255#64)) = true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 payload.length := by bv_bits
  have hfit : (BitVec.ofNat 64 payload.length).ule
      (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hne : BitVec.truncate 32 (BitVec.ofNat 64 payload.length) ≠ 0#32 := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64 -
      BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
    simp only [List.length_cons, List.length_append]; bv_arith
  unfold inputBytes heapU64EntryRegs heapU64LoopLocals heapU64SavedRegs
    MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (first
    | wp_done
    | (wp_step; wp_steps))

theorem heapVecU64_shortList_payload_model (first : UInt8) (payload suffix : List UInt8)
    (hp : first.toNat = 192 + payload.length) (hs : payload.length ≤ 55) :
    decodeBytesList (first :: (payload ++ suffix)) =
      .ok (payload, 1 + payload.length) := by
  have hfit : 1 + payload.length ≤ payload.length + suffix.length + 1 := by omega
  simp [decodeBytesList, decodeBytes, decodeHeader, hp,
    show ¬192 + payload.length < 128 by omega,
    show ¬192 + payload.length ≤ 183 by omega,
    show 192 ≤ 192 + payload.length ∧ 192 + payload.length ≤ 247 by omega,
    explicitHeader, hfit, Except.mapError, Except.bind, Bind.bind]

/-- A first child error is the exact failed export result, independently of
the bytes outside the enclosing list and of the mathematical recursion fuel. -/
theorem heapVecU64_shortList_error_model (first child : UInt8)
    (tail suffix : List UInt8) (e : DecodeError)
    (hp : first.toNat = 193 + tail.length) (hs : tail.length < 55)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    decodeVecU8Result (first :: ((child :: tail) ++ suffix)) = { error := e.code } := by
  have hh := heapVecU64_shortList_payload_model first (child :: tail) suffix
    (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
  simp only [decodeVecU8Result, decodeVecU8, decodeUIntList, hh, List.length_cons,
    decodeUIntItems, he,
    Except.bind, Bind.bind, Except.map, heapByteResult]

set_option hygiene false in
macro "heap64_long_list_enter " field:term "," width:term : tactic =>
  `(tactic| (
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by
      right; simp only [List.length_cons, List.length_nil] at hprefix; omega
    have hwidthNat : heap64LongWidth first = $width := by
      simp only [List.length_cons, List.length_nil] at hprefix
      simp [heap64LongWidth, hprefix]
    let rest : List UInt8 := $field ++ (payload ++ suffix)
    heap64_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    have hcompare : (BitVec.ofNat 64 (heap64LongWidth first)).ule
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
    have hstring : (BitVec.zeroExtend 64 first.toBitVec).ult 248#64 = false := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_arith
    have hrem : BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width) -
        BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil]
      bv_arith
    have hwireSize := hsize.symm
    clear hsize
    unfold inputBytes heapU64EntryRegs heapU64LoopLocals heapU64SavedRegs MallocngProcPreserved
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

/-- A canonical one-byte long-list length enters the same first-item state.
The payload is opaque here, so this covers both future success and child-error
paths. Only the complete outer header is assumed. -/
theorem heapVecU64_longList_one_enter [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out : BitVec 64)
    (hwidth : field.length = 1)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = heapPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 =
      BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 420#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 144#64) 144)
      (sepPost (fun sf => heapU64EntryRegs s0 sf out
        (first :: (field ++ (payload ++ suffix))).length payload.length suffix.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          heapU64LoopLocals (s0.sp - 144#64) (p + BitVec.ofNat 64 (1 + field.length))
            8#64 0 0 payload.length ∗
          memRegion (s0.sp - 104#64) 24 ∗ heapU64SavedRegs (s0.sp - 144#64) s0)) := by
  rcases field with _ | ⟨d0, tail⟩
  · simp at hwidth
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hwidth
      omega
    subst tail
    heap64_long_list_enter [d0], 1

end CaseStudies.AlloyRlp.Proofs
