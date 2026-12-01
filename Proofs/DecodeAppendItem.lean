module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical encodings of the small integer cases handled without a byte
accumulation loop. Larger u64 values use the same push cutpoint. -/
def appendSmallWire (value : UInt8) : List UInt8 :=
  if value.toNat = 0 then [128] else [value]

theorem appendSmallWire_decode (value : UInt8) (rest : List UInt8)
    (hv : value.toNat < 128) :
    decodeU64 (appendSmallWire value ++ rest) = .ok (value.toNat, 1) := by
  by_cases hz : value.toNat = 0
  · simp [appendSmallWire, hz, decodeU64, decodeUInt, decodeBytes, decodeHeader,
      explicitHeader, Except.mapError, Except.bind, Bind.bind, bigEndian]
  · have hne : value ≠ 0 := by intro he; subst value; exact hz rfl
    simp [appendSmallWire, hz, hv, hne, decodeU64, decodeUInt, decodeBytes, decodeHeader,
      Except.mapError, Except.bind, Bind.bind, bigEndian]

def appendItemStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- One real append iteration with spare capacity. It initializes exactly the
next u64 slot, retaining the raw-parts allocation and the borrowed wire bytes.
No allocator hypothesis is needed on this path. -/
theorem appendCore_small_item [RlpTierCHeapPlaced] (s0 : State)
    (value : UInt8) (rest : List UInt8) (p vec data : BitVec 64) (capacity length : Nat)
    (hv : value.toNat < 128) (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (appendSmallWire value ++ rest).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (appendSmallWire value ++ rest).length) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if rest.length = 0 then 708#64 else 340#64)) s0
      (appendRawVec vec data capacity length ∗
        ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (appendSmallWire value ++ rest).length) ∗
        inputBytes p (appendSmallWire value ++ rest) ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ (p + 1#64)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 rest.length) ∗
          inputBytes p (appendSmallWire value ++ rest) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value.toNat))) := by
  have hvb : value.toBitVec.toNat = value.toNat := rfl
  have hnecap : BitVec.ofNat 64 length ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hoff : BitVec.ofNat 64 length <<< 3 = BitVec.ofNat 64 (8 * length) := by bv_bits
  have hrest : rest.length < 2^64 := by
    unfold appendSmallWire at hb
    split at hb <;> simp only [List.cons_append, List.nil_append, List.length_cons] at hb <;> omega
  wp_conv_pre => rw [memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro oldWord
  by_cases hr : rest.length = 0
  all_goals
    simp only [hr, ↓reduceIte]
    have hguard : (BitVec.ofNat 64 rest.length == 0#64) = decide (rest.length = 0) := by
      by_cases hz : rest.length = 0
      · simp [hz]
      · have hne : BitVec.ofNat 64 rest.length ≠ 0#64 := by bv_arith
        simp [hz, hne]
    simp only [hr, decide_true, decide_false] at hguard
    simp only [Reg.x2, Reg.x8] at hx2 hx8
    unfold appendRawVec appendItemStable MallocngProcPreserved
    by_cases hz : value.toNat = 0
    · simp only [appendSmallWire, hz, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, inputBytes, List.map_cons, pointsToBytesRO_cons] at hx8 ⊢
      have he : BitVec.ofNat 64 value.toNat = 0#64 := by simp [hz]
      have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by bv_arith
      first | (wp_steps 20; wp_done) | (wp_steps 21; wp_done)
    · have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = false := by bv_bits
      have hnz : BitVec.zeroExtend 32 value.toBitVec ≠ 0#32 := by bv_arith
      have hval : BitVec.zeroExtend 64 value.toBitVec = BitVec.ofNat 64 value.toNat := by bv_bits
      simp only [appendSmallWire, hz, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, inputBytes, List.map_cons, pointsToBytesRO_cons] at hx8 ⊢
      have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by bv_arith
      first | (wp_steps 20; wp_done) | (wp_steps 21; wp_done)

end CaseStudies.AlloyRlp.Proofs
