module

public import CaseStudies.AlloyRlp.Proofs.ScalarFallbackModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- The fixed-array caller handles precisely the complete canonical short string. -/
def ArrayFallback (size : Nat) : List UInt8 → Prop
  | [] => True
  | first :: tail => first.toNat ≠ 128 + size ∨ tail.length < size

def arraySlowTag (bytes : List UInt8) : Nat :=
  let (flag, _, _, error) := outputFields bytes
  if error = 0 then (if flag = 1 then 7 else 5) else headerErrorTag error

theorem array_fallback_header_size (size : Nat) (hs : 2 ≤ size ∧ size ≤ 55)
    (first : UInt8) (tail : List UInt8) (hf : ArrayFallback size (first :: tail))
    (h : Header) (off : Nat) (hd : decodeHeader (first :: tail) = .ok (h, off)) :
    h.list = false → h.payloadLength ≠ size := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  simp only [ArrayFallback] at hf
  simp only [decodeHeader, explicitHeader] at hd
  repeat' split at hd
  all_goals simp_all
  all_goals rcases hd with ⟨rfl, rfl⟩
  all_goals simp_all
  all_goals omega

theorem array_fallback_model (size : Nat) (hs : 2 ≤ size ∧ size ≤ 55)
    (bytes : List UInt8) (hf : ArrayFallback size bytes) :
    (∃ e, decodeArray size bytes = .error e ∧
      scalarErrorCode (arraySlowTag bytes) = e.code) ∧ arraySlowTag bytes < 8 := by
  have hbig := decodeHeader_not_big bytes
  cases hd : decodeHeader bytes with
  | error e =>
    cases e <;>
      simp_all [decodeArray, decodeBytes, Except.mapError, Bind.bind,
        Except.bind, arraySlowTag, outputFields, headerErrorTag, scalarErrorCode,
        DecodeError.code, RlpError.code]
  | ok value =>
    rcases value with ⟨h, off⟩
    have hb := decodeHeader_bounds bytes h off hd
    have hl : ((bytes.drop off).take h.payloadLength).length = h.payloadLength := by
      simp only [List.length_take, List.length_drop]; omega
    have hsz : h.list = false → h.payloadLength ≠ size := by
      cases bytes with
      | nil => simp [decodeHeader] at hd
      | cons first tail => exact array_fallback_header_size size hs first tail hf h off hd
    cases h with
    | mk flag len =>
      dsimp only at hsz
      cases flag <;>
        simp_all [decodeArray, decodeBytes, Except.mapError, Bind.bind,
          Except.bind, arraySlowTag, outputFields, scalarErrorCode, DecodeError.code]

structure ArraySlowMemory where
  input : BitVec 64
  cursor : BitVec 64
  output : BitVec 64

def arrayFallbackSpec (size : Nat) (bytes : List UInt8) : Spec ArraySlowMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.cursor ∧ s.readReg64 .x8 = m.output ∧
      bytes.length < 2^64 ∧ m.input.toNat + bytes.length ≤ 2^64 ∧ ArrayFallback size bytes⌝ ∗
    inputBytes m.input bytes ∗ (m.cursor ↦₆₄ m.input) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion m.output 16
  post := fun m s0 sf =>
    ⌜(NonHeapProcPreserved s0 sf)⌝ ∗
    inputBytes m.input bytes ∗ memRegion m.cursor 16 ∗
    (m.output ↦₈ 1#8) ∗ memRegion (m.output + 1#64) 7 ∗
    ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 (arraySlowTag bytes))

end CaseStudies.AlloyRlp.Proofs
