module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanTruncated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

set_option hygiene false in
macro "raw_scan_long_entry " first:ident : tactic =>
  `(tactic| (
    raw_scan_short_facts $first
    have hw := rawLongWidth_bounds $first hp
    have hcmp : (184#32).ule (BitVec.zeroExtend 32 ($first).toBitVec) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ($first).toBitVec + 8#32) &&& 255#64)) =
          false := by bv_bits
    have hwidth : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ($first).toBitVec -
          (if (247#64).ult (BitVec.zeroExtend 64 ($first).toBitVec) = true
            then 4294967287#32 else 4294967223#32)) &&& 255#64 =
        BitVec.ofNat 64 (rawLongWidth $first) := by
      unfold rawLongWidth; split <;> bv_bits))

theorem raw_scan_long_missing_field [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < rawLongWidth first)
    (hb : (first :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: tail)) := by
  raw_scan_long_entry first
  have hmissing : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (rawLongWidth first)) = true := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 16 wp_step
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

theorem raw_scan_long_leading_zero [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : rawLongWidth first ≤ (0 :: tail).length)
    (hb : (first :: 0 :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: 0 :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 868#64) s0 (inputBytes (s0.readReg64 .x13) (first :: 0 :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: 0 :: tail)) := by
  raw_scan_long_entry first
  have hmissing : (BitVec.ofNat 64 (first :: 0 :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (rawLongWidth first)) = false := by
    simp only [List.length_cons] at *; bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 19 wp_step
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

theorem raw_scan_long_small [RlpRawPlaced] (s0 : State)
    (first d0 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 184 ∨ first.toNat = 248)
    (hd0 : 0 < d0.toNat ∧ d0.toNat < 56)
    (hb : (first :: d0 :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: d0 :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1104#64) s0 (inputBytes (s0.readReg64 .x13) (first :: d0 :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: d0 :: tail)) := by
  raw_scan_long_facts first, 1
  have hwidthfit : (BitVec.ofNat 64 (first :: d0 :: tail).length - 1#64).ult 1#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
  have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (BitVec.zeroExtend 64 d0.toBitVec).ult 56#64 = true := by bv_arith
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  iterate 25 wp_step
  unfold rawScanRejectPost rawScanStable MallocngProcPreserved
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_done

/-- Every canonical long child header, with arbitrary shallow payload and suffix. -/
theorem raw_scan_long_field_truncated [RlpRawPlaced] (s0 : State)
    (first : UInt8) (field tail : List UInt8)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hv : 56 ≤ bigEndian field)
    (hf : tail.length < bigEndian field)
    (hb : (first :: (field ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: (field ++ tail)).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 324#64) s0 (inputBytes (s0.readReg64 .x13) (first :: (field ++ tail)))
      (fun sf => rawScanHeaderPost s0 sf (first :: (field ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian field⟩ (1 + field.length)) := by
  cases field with
  | nil =>
    simp at hw
  | cons d0 f1 =>
    cases f1 with
    | nil =>
      exact raw_scan_long_one_truncated s0 first d0 tail (by simpa using hp) (by simpa [bigEndian] using hv) (by simpa [bigEndian] using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
    | cons d1 f2 =>
      cases f2 with
      | nil =>
        exact raw_scan_long_two_truncated s0 first d0 d1 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
      | cons d2 f3 =>
        cases f3 with
        | nil =>
          exact raw_scan_long_three_truncated s0 first d0 d1 d2 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
        | cons d3 f4 =>
          cases f4 with
          | nil =>
            exact raw_scan_long_four_truncated s0 first d0 d1 d2 d3 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
          | cons d4 f5 =>
            cases f5 with
            | nil =>
              exact raw_scan_long_five_truncated s0 first d0 d1 d2 d3 d4 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
            | cons d5 f6 =>
              cases f6 with
              | nil =>
                exact raw_scan_long_six_truncated s0 first d0 d1 d2 d3 d4 d5 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
              | cons d6 f7 =>
                cases f7 with
                | nil =>
                  exact raw_scan_long_seven_truncated s0 first d0 d1 d2 d3 d4 d5 d6 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
                | cons d7 f8 =>
                  cases f8 with
                  | nil =>
                    exact raw_scan_long_eight_truncated s0 first d0 d1 d2 d3 d4 d5 d6 d7 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
                  | cons d8 f9 =>
                    simp only [List.length_cons] at hw; omega

end CaseStudies.AlloyRlp.Proofs.Raw
