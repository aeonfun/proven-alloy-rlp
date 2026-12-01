module

public import CaseStudies.AlloyRlp.Proofs.StrModel
public import CaseStudies.AlloyRlp.Spec.HeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Successful String decoding copies exactly the validated payload. The
unrestricted suffix is outside both the validation and the returned buffer. -/
theorem heapString_success_model (bytes : List UInt8) (header : Header) (off : Nat)
    (hd : decodeHeader bytes = .ok (header, off)) (hl : header.list = false)
    (hv : Utf8Valid ((bytes.drop off).take header.payloadLength)) :
    decodeStringResult bytes =
      ⟨(bytes.drop off).take header.payloadLength, header.payloadLength,
        off + header.payloadLength, 0⟩ := by
  have hb := decodeHeader_bounds bytes header off hd
  have hlen : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  simp [decodeStringResult, decodeString, decodeStr, decodeBytes, hd, hl, hv,
    hlen, heapByteResult, Except.mapError, Except.bind, Bind.bind]

/-- Invalid UTF-8 discards every observable output field before any allocation. -/
theorem heapString_invalidUtf8_model (bytes : List UInt8) (header : Header) (off : Nat)
    (hd : decodeHeader bytes = .ok (header, off)) (hl : header.list = false)
    (hv : ¬Utf8Valid ((bytes.drop off).take header.payloadLength)) :
    decodeStringResult bytes = { error := 11 } := by
  simp [decodeStringResult, decodeString, decodeStr, decodeBytes, hd, hl, hv,
    heapByteResult, Except.mapError, Except.bind, Bind.bind, DecodeError.code]

/-- Complete lists fail as a String regardless of their payload contents. -/
theorem heapString_list_model (bytes : List UInt8) (header : Header) (off : Nat)
    (hd : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) :
    decodeStringResult bytes = { error := 9 } := by
  simp [decodeStringResult, decodeString, decodeStr, decodeBytes, hd, hl,
    heapByteResult, Except.mapError, Except.bind, Bind.bind, DecodeError.code]

/-- Structural RLP failures retain their reviewed error precedence. -/
theorem heapString_header_error_model (bytes : List UInt8) (e : RlpError)
    (hd : decodeHeader bytes = .error e) :
    decodeStringResult bytes = { error := e.code } := by
  simp [decodeStringResult, decodeString, decodeStr, decodeBytes, hd,
    heapByteResult, Except.mapError, Except.bind, Bind.bind, DecodeError.code]

/-- The ordinary reviewed resource ceiling excludes Rust's signed-length
panic from every successful payload, without a separate input restriction. -/
theorem heapString_payload_request (h : HeapContext) (bytes : List UInt8)
    (header : Header) (off : Nat) (s : State)
    (hd : decodeHeader bytes = .ok (header, off))
    (hfit : HeapResourcesFit h bytes.length s) :
    header.payloadLength < 2^63 ∧
      header.payloadLength ≤ heapMaxRequest bytes.length := by
  have hb := decodeHeader_bounds bytes header off hd
  rcases hfit with ⟨hreq, _⟩
  unfold heapMaxRequest VerifiedLibraries.Mallocng.MallocngMaxAllocSize at hreq
  unfold heapMaxRequest
  omega

/-- The actual UTF-8 table in the heap image agrees with the validator's
reviewed table. No regenerated export is used. -/
theorem heapString_utf8_table_eq :
    alloyRlpHeapPlacedData25 = VerifiedLibraries.RustStd.corePlacedData1 := by decide

/-- Non-allocator library data retained while the String method borrows its
UTF-8 width table. Writable static objects remain in this separating frame. -/
def heapStringDataFrame (mpl : Obj.MultiPlacement) : SepProp :=
  Obj.sepAll (((alloyRlpHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym).filter fun d =>
      d.sym != "core:.rodata..Lanon.208").map fun d =>
    if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d)
    else pointsToBytes (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d))

theorem heapString_library_data (mpl : Obj.MultiPlacement) :
    heapLibraryData mpl =
      pointsToBytesRO (mpl.ρ "core:.rodata..Lanon.208")
        VerifiedLibraries.RustStd.corePlacedData1 ∗ heapStringDataFrame mpl := by
  rw [← heapString_utf8_table_eq]
  simp [heapLibraryData, heapStringDataFrame, heapAllocatorSymbols,
    alloyRlpHeapMultiLib, alloyRlpHeapData, Obj.sepAll]
  ac_rfl

end CaseStudies.AlloyRlp.Proofs
