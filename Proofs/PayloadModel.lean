module

public import CaseStudies.AlloyRlp.Proofs.Model
public import CaseStudies.AlloyRlp.Spec.Contracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

theorem payload_offset (n off : BitVec 64) : n - (n - off) = off := by bv_lin
theorem payload_consumed (n off size : BitVec 64) :
    size - (n - off) + n = off + size := by bv_lin
theorem payload_literal (n : BitVec 64) : 1#64 - n + n = 1#64 := by bv_lin

theorem decodeHeader_bounds (bytes : List UInt8) (h : Header) (off : Nat)
    (ok : decodeHeader bytes = .ok (h, off)) :
    off + h.payloadLength ≤ bytes.length := by
  cases bytes with
  | nil => simp [decodeHeader] at ok
  | cons first tail =>
    simp only [decodeHeader, explicitHeader] at ok
    repeat' split at ok
    all_goals simp_all
    all_goals rcases ok with ⟨rfl, rfl⟩
    all_goals simp_all

def payloadFields (isList : Bool) (bytes : List UInt8) : Nat × Nat × Nat × Nat :=
  let (flag, size, off, err) := outputFields bytes
  if err = 0 then
    if (flag == 1) = isList then (off, size, off + size, 0)
    else (0, 0, 0, if isList then 8 else 9)
  else (0, 0, 0, err)

theorem payloadFields_eq (isList : Bool) (bytes : List UInt8) :
    payloadFields isList bytes = sliceFields (decodeBytes isList bytes) := by
  unfold payloadFields outputFields decodeBytes
  cases hd : decodeHeader bytes with
  | error e =>
    cases e <;> simp [Except.mapError, Bind.bind, Except.bind, RlpError.code, DecodeError.code, sliceFields]
  | ok value =>
    rcases value with ⟨h, off⟩
    have hb := decodeHeader_bounds bytes h off hd
    have hl : ((bytes.drop off).take h.payloadLength).length = h.payloadLength := by
      simp only [List.length_take, List.length_drop]
      omega
    cases h with
    | mk flag size =>
      cases flag <;> cases isList <;>
        simp [Except.mapError, Bind.bind, Except.bind, sliceFields, DecodeError.code, hl]

def payloadSpec (isList : Bool) (bytes : List UInt8) :
    Spec (BitVec 64 × BitVec 64) where
  pre := fun (buf, out) s =>
    ⌜s.readReg64 .x0 = buf ∧ s.readReg64 .x1 = BitVec.ofNat 64 bytes.length ∧
      s.readReg64 .x2 = out ∧ s.readReg64 .x3 = (if isList then 1#64 else 0#64) ∧
      bytes.length < 2^64 ∧ buf.toNat + bytes.length ≤ 2^64 ∧
      out.toNat + 32 ≤ 2^64⌝ ∗ inputBytes buf bytes ∗ memRegion out 32
  post := fun (buf, out) s0 sf =>
    let (a, b, c, d) := payloadFields isList bytes
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 d ∧ NonHeapProcPreserved s0 sf⌝ ∗ inputBytes buf bytes ∗
      outputWords out (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
        (BitVec.ofNat 64 c) (BitVec.ofNat 64 d)

end CaseStudies.AlloyRlp.Proofs
