module

public import CaseStudies.AlloyRlp.Proofs.NestedChildSlow
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FallbackItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Child registers which survive scalar failure before result construction. -/
def nestedChildErrorStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
    MallocngProcPreserved s0 sf

theorem nestedChild_item_zero_error [RlpTierCHeapPlaced] (s0 : State)
    (cursor data : BitVec 64) (capacity length : Nat) (rest : List UInt8)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 740#64) s0
      (heapU8LoopLocals s0.sp cursor data capacity length (0 :: rest).length ∗
        pointsToBytesRO cursor ((0 :: rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ nestedChildErrorStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data capacity length (0 :: rest).length ∗
          pointsToBytesRO cursor ((0 :: rest).map UInt8.toBitVec))) := by
  unfold heapU8LoopLocals nestedChildErrorStable MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

/-- The Besu-class noncanonical item is rejected before pushing or advancing
the wire, including when a partially filled or full allocation exists. -/
theorem nestedChild_item_besu_error [RlpTierCHeapPlaced] (s0 : State)
    (cursor data : BitVec 64) (capacity length : Nat) (second : UInt8) (rest : List UInt8)
    (hs : second.toNat < 128) (hb : (129 :: second :: rest).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: rest).length) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 740#64) s0
      (heapU8LoopLocals s0.sp cursor data capacity length (129 :: second :: rest).length ∗
        pointsToBytesRO cursor ((129 :: second :: rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x19 = 3#64 ∧ nestedChildErrorStable s0 sf)
        (heapU8LoopLocals s0.sp cursor data capacity length (129 :: second :: rest).length ∗
          pointsToBytesRO cursor ((129 :: second :: rest).map UInt8.toBitVec))) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have htwo : BitVec.ofNat 64 (129 :: second :: rest).length ≠ 1#64 := by
    simp only [List.length_cons] at *; bv_arith
  simp only [Reg.x8] at hx8
  unfold heapU8LoopLocals nestedChildErrorStable MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

theorem nestedChild_fallback_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : U8Fallback (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 476#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail))
      (sepPost (nestedChildErrorStable s0)
        (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
          inputBytes p (first :: tail))) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlo : 129 ≤ first.toNat := by rcases hf with hf | ⟨hf, _⟩ <;> omega
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hlow : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) &&& 127#32 =
      BitVec.ofNat 32 (first.toNat - 128) := by bv_bits
  have hnz : BitVec.ofNat 32 (first.toNat - 128) ≠ 0#32 := by bv_arith
  simp only [Reg.x8] at hx8
  unfold heapU8LoopLocals nestedChildErrorStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  rcases hf with hbig | ⟨hp, rfl⟩
  · have hne : BitVec.ofNat 32 (first.toNat - 128) ≠ 1#32 := by bv_arith
    wp_steps
    wp_done
  · have hone : BitVec.ofNat 32 (first.toNat - 128) = 1#32 := by bv_arith
    wp_steps
    wp_done


end CaseStudies.AlloyRlp.Proofs
