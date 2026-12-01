module

public import CaseStudies.AlloyRlp.Proofs.ScalarModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- The integer caller handles every complete short string fitting its width.
Only oversized prefixes and incomplete small payloads reach its slow callee. -/
def ScalarFallback (width : Nat) : List UInt8 → Prop
  | [] => True
  | first :: tail =>
    128 + width < first.toNat ∨
      129 ≤ first.toNat ∧ first.toNat ≤ 128 + width ∧ tail.length < first.toNat - 128

theorem scalar_fallback_header_size (width : Nat) (hw : width ≤ 16)
    (first : UInt8) (tail : List UInt8) (hf : ScalarFallback width (first :: tail))
    (h : Header) (off : Nat) (hd : decodeHeader (first :: tail) = .ok (h, off)) :
    h.list = false → width < h.payloadLength := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  simp only [ScalarFallback] at hf
  simp only [decodeHeader, explicitHeader] at hd
  repeat' split at hd
  all_goals simp_all
  all_goals rcases hd with ⟨rfl, rfl⟩
  all_goals simp_all
  all_goals omega

theorem scalar_fallback_model (width : Nat) (hw : width ≤ 16)
    (bytes : List UInt8) (hf : ScalarFallback width bytes) :
    (∃ e, decodeUInt width bytes = .error e ∧
      scalarErrorCode (u8SlowTag bytes) = e.code) ∧ u8SlowTag bytes < 8 := by
  have hbig := decodeHeader_not_big bytes
  cases hd : decodeHeader bytes with
  | error e =>
    cases e <;>
      simp_all [decodeUInt, decodeBytes, Except.mapError, Bind.bind,
        Except.bind, u8SlowTag, outputFields, headerErrorTag, scalarErrorCode,
        DecodeError.code, RlpError.code]
  | ok value =>
    rcases value with ⟨h, off⟩
    have hb := decodeHeader_bounds bytes h off hd
    have hl : ((bytes.drop off).take h.payloadLength).length = h.payloadLength := by
      simp only [List.length_take, List.length_drop]; omega
    have hs : h.list = false → width < h.payloadLength := by
      cases bytes with
      | nil => simp [decodeHeader] at hd
      | cons first tail => exact scalar_fallback_header_size width hw first tail hf h off hd
    cases h with
    | mk flag size =>
      dsimp only at hs
      cases flag <;>
        simp_all [decodeUInt, decodeBytes, Except.mapError, Bind.bind,
          Except.bind, u8SlowTag, outputFields, scalarErrorCode, DecodeError.code]

theorem scalar_fallback_fields (width : Nat) (hw : width ≤ 16)
    (bytes : List UInt8) (hf : ScalarFallback width bytes) :
    scalarFields (decodeUInt width bytes) = (0, 0, 0, scalarErrorCode (u8SlowTag bytes)) := by
  obtain ⟨⟨e, he, hc⟩, _⟩ := scalar_fallback_model width hw bytes hf
  simp [scalarFields, he, hc]

structure ScalarFallbackMemory where
  input : BitVec 64
  cursor : BitVec 64
  output : BitVec 64
  sp : BitVec 64

def scalarFallbackSpec (width : Nat) (bytes : List UInt8) : Spec ScalarFallbackMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.cursor ∧ s.readReg64 .x8 = m.output ∧
      s.sp = m.sp ∧ 32 ≤ m.sp.toNat ∧
      bytes.length < 2^64 ∧ m.input.toNat + bytes.length ≤ 2^64 ∧ ScalarFallback width bytes⌝ ∗
    inputBytes m.input bytes ∗ (m.cursor ↦₆₄ m.input) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion m.output 16 ∗
    memRegion (m.sp - 32#64) 32
  post := fun m s0 sf =>
    ⌜(NonHeapProcPreserved s0 sf)⌝ ∗
    inputBytes m.input bytes ∗ memRegion m.cursor 16 ∗
    (m.output ↦₆₄ BitVec.ofNat 64 (u8SlowTag bytes)) ∗ memRegion (m.output + 8#64) 8 ∗
    memRegion (m.sp - 32#64) 32

end CaseStudies.AlloyRlp.Proofs
