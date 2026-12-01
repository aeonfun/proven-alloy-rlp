module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanLiteral

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Uniform successful child-header cut point for the shallow counting pass. -/
def rawScanHeaderPost (s0 sf : State) (bytes : List UInt8)
    (header : Header) (off : Nat) (Q : SepProp) : Prop :=
  rawScanStable s0 sf ∧
    sf.readReg64 .x9 = BitVec.ofNat 64 (bytes.length - off) ∧
    sf.readReg64 .x15 = s0.readReg64 .x13 + BitVec.ofNat 64 off ∧
    sf.readReg64 .x14 = BitVec.ofNat 64 header.payloadLength ∧
    (Q ⊢ inputBytes (s0.readReg64 .x13) bytes)

set_option hygiene false in
macro "raw_scan_short_facts " first:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits))

/-- Short string headers other than the canonical-single-byte special case. -/
theorem raw_scan_short_string [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129)
    (hb : (first :: tail).length < 2^64) (hf : first.toNat - 128 ≤ tail.length)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 836#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanHeaderPost s0 sf (first :: tail) ⟨false, first.toNat - 128⟩ 1) := by
  raw_scan_short_facts first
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
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

/-- Short list children are validated only as headers; descendants are opaque. -/
theorem raw_scan_short_list [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hb : (first :: tail).length < 2^64) (hf : first.toNat - 192 ≤ tail.length)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 836#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanHeaderPost s0 sf (first :: tail) ⟨true, first.toNat - 192⟩ 1) := by
  raw_scan_short_facts first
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
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

/-- Canonical explicit single-byte string header. -/
theorem raw_scan_81 [RlpRawPlaced] (s0 : State)
    (second : UInt8) (tail : List UInt8) (hp : 128 ≤ second.toNat)
    (hb : (129 :: second :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: tail).length)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 836#64) s0 (inputBytes (s0.readReg64 .x13) (129 :: second :: tail))
      (fun sf => rawScanHeaderPost s0 sf (129 :: second :: tail) ⟨false, 1⟩ 1) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = true := by bv_bits
  have hnz : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps 15
  unfold rawScanHeaderPost rawScanStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

/-- Rejected child headers retain the caller and borrowed bytes at the shared
error epilogue entry. -/
def rawScanRejectPost (s0 sf : State) (bytes : List UInt8) (Q : SepProp) : Prop :=
  rawScanStable s0 sf ∧ (Q ⊢ inputBytes (s0.readReg64 .x13) bytes)

theorem raw_scan_81_noncanonical [RlpRawPlaced] (s0 : State)
    (second : UInt8) (tail : List UInt8) (hp : second.toNat < 128)
    (hb : (129 :: second :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: tail).length)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 140#64) s0 (inputBytes (s0.readReg64 .x13) (129 :: second :: tail))
      (fun sf => rawScanRejectPost s0 sf (129 :: second :: tail)) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have hnz : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps 13
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

theorem raw_scan_81_empty [RlpRawPlaced] (s0 : State)
    (hx8 : s0.readReg64 .x8 = 1#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) [129])
      (fun sf => rawScanRejectPost s0 sf [129]) := by
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil,
    sepConj_emp]
  wp_steps 11
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil,
    sepConj_emp]
  wp_done

theorem raw_scan_short_string_truncated [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129)
    (hb : (first :: tail).length < 2^64) (hf : tail.length < first.toNat - 128)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: tail)) := by
  raw_scan_short_facts first
  have hsize : BitVec.ofNat 64 first.toNat &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hsize2 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
  have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) ≠ 1#32 := by bv_arith
  have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hult : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (first.toNat - 128)) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 12 wp_step
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

theorem raw_scan_short_list_truncated [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hb : (first :: tail).length < 2^64) (hf : tail.length < first.toNat - 192)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: tail)) := by
  raw_scan_short_facts first
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hsize2 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (first.toNat - 192)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hult : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (first.toNat - 192)) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 16 wp_step
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [List.length_cons, Nat.add_sub_cancel, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
