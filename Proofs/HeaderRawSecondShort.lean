module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Live caller, allocation and loop state preserved by the second child-header parser. -/
def rawSecondHeaderStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x8 = s0.readReg64 .x8 ∧
  sf.readReg64 .x15 = s0.readReg64 .x15 ∧ sf.readReg64 .x16 = s0.readReg64 .x16 ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
  sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
  sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
  sf.readReg64 .x29 = s0.readReg64 .x29 ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Validated second-pass child-header cut point. -/
def rawSecondHeaderPost (s0 sf : State) (bytes : List UInt8)
    (header : Header) (off : Nat) (Q : SepProp) : Prop :=
  rawSecondHeaderStable s0 sf ∧
    sf.readReg64 .x9 = BitVec.ofNat 64 (bytes.length - off) ∧
    sf.readReg64 .x25 = s0.readReg64 .x19 + BitVec.ofNat 64 off ∧
    sf.readReg64 .x28 = BitVec.ofNat 64 header.payloadLength ∧
    (Q ⊢ inputBytes (s0.readReg64 .x19) bytes)

/-- Literal item header in the real first pass. The input byte is borrowed
and returned unchanged; no stack or allocator ownership is needed here. -/
theorem raw_second_literal_header [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: tail))
      (fun sf Q => rawSecondHeaderStable s0 sf ∧
        sf.readReg64 .x9 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = s0.readReg64 .x19 ∧ sf.readReg64 .x28 = 1#64 ∧
        (Q ⊢ inputBytes (s0.readReg64 .x19) (first :: tail))) := by
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 6 wp_step
  unfold rawSecondHeaderStable MallocngProcPreserved
  wp_done

set_option hygiene false in
macro "raw_second_short_facts " first:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits))

/-- Short string headers other than the canonical-single-byte special case. -/
theorem raw_second_short_string [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129)
    (hb : (first :: tail).length < 2^64) (hf : first.toNat - 128 ≤ tail.length)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: tail).length)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: tail))
      (fun sf => rawSecondHeaderPost s0 sf (first :: tail) ⟨false, first.toNat - 128⟩ 1) := by
  raw_second_short_facts first
  have hsize : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hsize2 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
  have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith
  have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
    simp only [List.length_cons] at *; bv_arith
  have hult : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (first.toNat - 128)) = false := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 12 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

/-- Short list children are validated only as headers; descendants are opaque. -/
theorem raw_second_short_list [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hb : (first :: tail).length < 2^64) (hf : first.toNat - 192 ≤ tail.length)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: tail).length)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: tail))
      (fun sf => rawSecondHeaderPost s0 sf (first :: tail) ⟨true, first.toNat - 192⟩ 1) := by
  raw_second_short_facts first
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hsize2 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (first.toNat - 192)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
    simp only [List.length_cons] at *; bv_arith
  have hult : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (first.toNat - 192)) = false := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 16 wp_step
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

/-- Canonical explicit single-byte string header. -/
theorem raw_second_81 [RlpRawPlaced] (s0 : State)
    (second : UInt8) (tail : List UInt8) (hp : 128 ≤ second.toNat)
    (hb : (129 :: second :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (129 :: second :: tail).length)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (129 :: second :: tail))
      (fun sf => rawSecondHeaderPost s0 sf (129 :: second :: tail) ⟨false, 1⟩ 1) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = true := by bv_bits
  have hnz : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps 15
  unfold rawSecondHeaderPost rawSecondHeaderStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
