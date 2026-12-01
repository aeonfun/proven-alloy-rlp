module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Proofs.PayloadContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64
set_option autoImplicit false

/-- A first child header error ends the item parser before another child. -/
theorem nestedVec_items_first_header_error (payload : List UInt8) (e : DecodeError)
    (hne : payload ≠ []) (he : decodeBytesList payload = .error e) :
    decodeVecU8Items payload.length payload = .error e := by
  cases payload with
  | nil => exact False.elim (hne rfl)
  | cons first tail =>
    simp only [List.length_cons, decodeVecU8Items, decodeVecU8, decodeUIntList, he,
      Except.bind, Bind.bind, Except.map]

/-- The independent nested model reports that exact first-child error. -/
theorem nestedVec_first_header_error_model (bytes : List UInt8) (header : Header)
    (off : Nat) (e : DecodeError) (hh : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hpos : 0 < header.payloadLength)
    (he : decodeBytesList ((bytes.drop off).take header.payloadLength) = .error e) :
    decodeVecVecU8 bytes = .error e := by
  have hb := decodeHeader_bounds bytes header off hh
  have hn : (bytes.drop off).take header.payloadLength ≠ [] := by
    intro hz
    have hs := congrArg List.length hz
    simp only [List.length_take, List.length_drop, List.length_nil] at hs
    omega
  have hi := nestedVec_items_first_header_error _ e hn he
  have hs : decodeBytesList bytes = .ok ((bytes.drop off).take header.payloadLength, off + header.payloadLength) := by
    simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
  simp only [decodeVecVecU8, hs, Except.bind, Bind.bind, hi]

/-- This resource-free branch cannot supply a successful nested result. -/
theorem nestedVec_first_header_error_not_success (bytes : List UInt8)
    (values : List (List UInt8)) (consumed : Nat)
    (ho : decodeVecVecU8 bytes = .ok (values, consumed)) :
    ¬ TierCNestedDecodeFirstChildHeaderError bytes := by
  rintro ⟨header, off, e, hh, hl, hpos, he⟩
  have hf := nestedVec_first_header_error_model bytes header off e hh hl hpos he
  rw [ho] at hf
  contradiction

end CaseStudies.AlloyRlp.Proofs
