module

public import CaseStudies.AlloyRlp.Proofs.PayloadModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

/-- Exactly the inputs reaching the outlined u8 decoder from its fast callers. -/
def U8Fallback : List UInt8 → Prop
  | [] => True
  | first :: tail => 130 ≤ first.toNat ∨ first.toNat = 129 ∧ tail = []

def headerErrorTag : Nat → Nat
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | 4 => 4
  | _ => 8

def u8SlowTag (bytes : List UInt8) : Nat :=
  let (flag, _, _, error) := outputFields bytes
  if error = 0 then (if flag = 1 then 7 else 0) else headerErrorTag error

def scalarErrorCode : Nat → Nat
  | 0 => 6
  | 1 => 3
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 7
  | 6 => 8
  | 7 => 9
  | _ => 12

theorem decodeHeader_not_big (bytes : List UInt8) :
    decodeHeader bytes ≠ .error .inputTooBig := by
  cases bytes with
  | nil => simp [decodeHeader]
  | cons first tail =>
    have hu : first.toNat < 256 := first.toBitVec.isLt
    simp only [decodeHeader]
    split
    · simp
    · split
      · simp only [explicitHeader]; repeat' split <;> simp_all
      · split
        · simp only [explicitHeader]; split <;> simp_all
        · have hw : first.toNat - (if 248 ≤ first.toNat then 247 else 183) ≤ 8 := by
            split <;> omega
          have hb := bigEndian_fits
            (tail.take (first.toNat - (if 248 ≤ first.toNat then 247 else 183)))
            (by simp only [List.length_take]; omega)
          repeat' split
          all_goals simp_all [explicitHeader]
          all_goals first | omega | (split <;> simp_all)

theorem fallback_header_size (first : UInt8) (tail : List UInt8)
    (hf : U8Fallback (first :: tail)) (h : Header) (off : Nat)
    (hd : decodeHeader (first :: tail) = .ok (h, off)) :
    h.list = false → 2 ≤ h.payloadLength := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  simp only [U8Fallback] at hf
  simp only [decodeHeader, explicitHeader] at hd
  repeat' split at hd
  all_goals simp_all
  all_goals rcases hd with ⟨rfl, rfl⟩
  all_goals simp_all
  all_goals rcases hf with hf | ⟨hf, rfl⟩ <;> try simp_all
  all_goals omega

theorem u8_fallback_model (bytes : List UInt8) (hf : U8Fallback bytes) :
    (∃ e, decodeU8 bytes = .error e ∧
      scalarErrorCode (u8SlowTag bytes) = e.code) ∧ u8SlowTag bytes < 8 := by
  have hbig := decodeHeader_not_big bytes
  cases hd : decodeHeader bytes with
  | error e =>
    cases e <;>
      simp_all [decodeU8, decodeUInt, decodeBytes, Except.mapError, Bind.bind,
        Except.bind, u8SlowTag, outputFields, headerErrorTag, scalarErrorCode,
        DecodeError.code, RlpError.code]
  | ok value =>
    rcases value with ⟨h, off⟩
    have hb := decodeHeader_bounds bytes h off hd
    have hl : ((bytes.drop off).take h.payloadLength).length = h.payloadLength := by
      simp only [List.length_take, List.length_drop]; omega
    have hs : h.list = false → 2 ≤ h.payloadLength := by
      cases bytes with
      | nil => simp [decodeHeader] at hd
      | cons first tail => exact fallback_header_size first tail hf h off hd
    cases h with
    | mk flag size =>
      dsimp only at hs
      have hs' : flag = false → 1 < size := by intro h; have := hs h; omega
      cases flag <;>
        simp_all [decodeU8, decodeUInt, decodeBytes, Except.mapError, Bind.bind,
          Except.bind, u8SlowTag, outputFields, scalarErrorCode,
          DecodeError.code]

theorem bool_fallback_fields (bytes : List UInt8) (hf : U8Fallback bytes) :
    boolFields bytes = (0, 0, 0, scalarErrorCode (u8SlowTag bytes)) := by
  obtain ⟨⟨e, he, hc⟩, _⟩ := u8_fallback_model bytes hf
  simp [boolFields, decodeBool, he, Bind.bind, Except.bind, scalarFields, Except.map, hc]

def u8FallbackSpec (bytes : List UInt8) : Spec (BitVec 64 × BitVec 64 × BitVec 64) where
  pre := fun (buf, cursor, out) s =>
    ⌜s.readReg64 .x0 = cursor ∧ s.readReg64 .x8 = out ∧
      bytes.length < 2^64 ∧ buf.toNat + bytes.length ≤ 2^64 ∧ U8Fallback bytes⌝ ∗
    inputBytes buf bytes ∗ (cursor ↦₆₄ buf) ∗
    ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion out 16
  post := fun (buf, cursor, out) s0 sf =>
    ⌜(NonHeapProcPreserved s0 sf)⌝ ∗
    inputBytes buf bytes ∗ memRegion cursor 16 ∗
    (out ↦₆₄ BitVec.ofNat 64 (u8SlowTag bytes)) ∗ memRegion (out + 8#64) 8

end CaseStudies.AlloyRlp.Proofs
