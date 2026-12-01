module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical one-byte integer items, used to describe a successful loop step. -/
def heapU8Wire (value : UInt8) : List UInt8 :=
  if value.toNat = 0 then [128]
  else if value.toNat < 128 then [value] else [129, value]

theorem heapU8Wire_length (value : UInt8) :
    1 ≤ (heapU8Wire value).length ∧ (heapU8Wire value).length ≤ 2 := by
  by_cases hz : value.toNat = 0 <;> by_cases hs : value.toNat < 128 <;>
    simp [heapU8Wire, hz, hs]

theorem heapU8Wire_decode (value : UInt8) (suffix : List UInt8) :
    decodeUInt 1 (heapU8Wire value ++ suffix) =
      .ok (value.toNat, (heapU8Wire value).length) := by
  have hb : value.toNat < 256 := value.toBitVec.isLt
  by_cases hz : value.toNat = 0
  · simp [heapU8Wire, hz, decodeUInt, decodeBytes, decodeHeader,
      explicitHeader, bigEndian, Except.mapError, Except.bind, Bind.bind]
  · by_cases hs : value.toNat < 128
    · have hne : value ≠ 0 := by
        intro he; subst value; exact hz rfl
      simp [heapU8Wire, hz, hs, decodeUInt, decodeBytes, decodeHeader,
        bigEndian, hne, Except.mapError, Except.bind, Bind.bind]
    · have hfit : 1 + 1 ≤ (129 :: value :: suffix).length := by simp
      have hne : value ≠ 0 := by
        intro he; subst value; exact hz rfl
      simp [heapU8Wire, hz, hs, decodeUInt, decodeBytes, decodeHeader,
        explicitHeader, bigEndian, hne, Except.mapError, Except.bind, Bind.bind]

def heapU8LoopLocals (sp cursor data : BitVec 64) (capacity length remaining : Nat) : SepProp :=
  (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
    ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    ((sp + 24#64) ↦₆₄ cursor) ∗ ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining)

def heapU8ItemStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Actual block-12 loop body, with room for one item in the current allocation.
The target is the next loop iteration, or the success epilogue for the last item.
No allocator contract or external hook is assumed. -/
theorem heapVecU8_item [RlpHeapPlaced] (value : UInt8) (rest : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if rest.length = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp p data capacity length (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) 1)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (length + 1) ∧ heapU8ItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
          data capacity (length + 1) rest.length ∗
          pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) [value.toBitVec])) := by
  have hv : value.toBitVec.toNat = value.toNat := rfl
  have hvb : value.toNat < 256 := value.toBitVec.isLt
  have hnecap : BitVec.ofNat 64 length ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hrest : rest.length < 2^64 := by
    simp only [List.length_append] at hb
    omega
  wp_conv_pre => rw [memRegion_one]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro oldByte
  by_cases hr : rest.length = 0
  all_goals
    simp only [hr, ↓reduceIte]
    have hguard : (BitVec.ofNat 64 rest.length == 0#64) = decide (rest.length = 0) := by
      by_cases hz : rest.length = 0
      · simp [hz]
      · have hne : BitVec.ofNat 64 rest.length ≠ 0#64 := by bv_arith
        simp [hz, hne]
    simp only [hr, decide_true, decide_false] at hguard
    simp only [Reg.x8, Reg.x21] at hx8 hx21
    unfold heapU8LoopLocals heapU8ItemStable MallocngProcPreserved
    by_cases hz : value.toNat = 0
    · have he : value.toBitVec = 0#8 := by bv_arith
      simp only [heapU8Wire, hz, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, List.map_cons]
      simp only [heapU8Wire, hz, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons] at hx8
      have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 =
          BitVec.ofNat 64 rest.length := by bv_arith
      simp only [pointsToBytesRO_cons]
      wp_steps 20
      wp_done
    · by_cases hs : value.toNat < 128
      · have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = false := by bv_bits
        have hnonzero : BitVec.zeroExtend 32 value.toBitVec ≠ 0#32 := by bv_arith
        have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 value.toBitVec) &&& 255#64 =
            BitVec.zeroExtend 64 value.toBitVec := by bv_bits
        simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil, List.map_cons]
        simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons] at hx8
        have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 =
            BitVec.ofNat 64 rest.length := by bv_arith
        simp only [pointsToBytesRO_cons]
        wp_steps 17
        wp_done
      · have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = true := by bv_bits
        have hbyte : BitVec.zeroExtend 8
            (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 value.toBitVec) &&& 255#64) =
              value.toBitVec := by bv_bits
        simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons, List.length_nil, List.map_cons]
        simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
          List.length_cons] at hx8
        have hcount : BitVec.ofNat 64 (rest.length + 1 + 1) - 2#64 =
            BitVec.ofNat 64 rest.length := by bv_arith
        have htwo : BitVec.ofNat 64 (rest.length + 1 + 1) ≠ 1#64 := by
          simp only [heapU8Wire, hz, hs, ↓reduceIte, List.length_append,
            List.length_cons, List.length_nil] at hb
          bv_arith
        simp only [pointsToBytesRO_cons]
        wp_steps 25
        wp_done

end CaseStudies.AlloyRlp.Proofs
