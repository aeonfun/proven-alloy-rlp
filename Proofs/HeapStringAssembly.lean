module

public import CaseStudies.AlloyRlp.Proofs.HeapStringSuccess
public import CaseStudies.AlloyRlp.Proofs.HeapStringInvalid
public import CaseStudies.AlloyRlp.Proofs.HeapStringEmpty
public import CaseStudies.AlloyRlp.Proofs.HeapStringHeaderShort
public import CaseStudies.AlloyRlp.Proofs.HeapStringHeaderLong
public import CaseStudies.AlloyRlp.Proofs.HeapStringLongParsed
public import CaseStudies.AlloyRlp.Proofs.HeapStringLongError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The reviewed header model on a complete nonzero long length field. -/
theorem heapString_long_header_model (first : UInt8) (field tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hw : field.length = heapLongWidth first) (hz : field.head? ≠ some 0) :
    decodeHeader (first :: (field ++ tail)) =
      if bigEndian field < 56 then .error .nonCanonicalSize
      else if bigEndian field ≤ tail.length then
        .ok (⟨decide (248 ≤ first.toNat), bigEndian field⟩, 1 + field.length)
      else .error .inputTooShort := by
  have hbounds := heapLongWidth_bounds first hp
  have hsize := bigEndian_fits field (by omega)
  have h1 : ¬first.toNat < 128 := by omega
  have h2 : ¬first.toNat ≤ 183 := by omega
  have h3 : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hwidth : first.toNat - (if 248 ≤ first.toNat then 247 else 183) = field.length := hw.symm
  have hfull : (1 + field.length + bigEndian field ≤ field.length + tail.length + 1) ↔
      bigEndian field ≤ tail.length := by omega
  have hsmall : (bigEndian field ≤ 55) ↔ bigEndian field < 56 := by omega
  simp only [decodeHeader, h1, h2, h3, ite_false, hwidth, List.take_left,
    Nat.lt_irrefl, hz, Nat.not_le.mpr hsize, explicitHeader, List.length_cons, List.length_append,
    hfull, hsmall]

/-- A parsed nonempty string has exactly the success or UTF-8 error branch.
Both alternatives are discharged by checked executions of the real method. -/
theorem heapString_parsed_header [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (bytes initial : List UInt8) (header : Header) (off : Nat)
    (hd : decodeHeader bytes = .ok (header, off)) (hl : header.list = false)
    (hp : 0 < header.payloadLength)
    (hbody : ∀ svc, let prog := (heapSvcPC6 svc).rebase heapPl6.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
          (heapDecodeStrParsedSpec heapMpl bytes off header.payloadLength))) :
    let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))) := by
  by_cases hv : Utf8Valid ((bytes.drop off).take header.payloadLength)
  · exact heapString_parsed_success ctx hAlloc bytes initial off header.payloadLength
      (decodeHeader_bounds bytes header off hd) hp hv
      (heapString_success_model bytes header off hd hl hv) hbody
  · exact heapString_parsed_invalid { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
      bytes initial off header.payloadLength hv
      (heapString_invalidUtf8_model bytes header off hd hl hv) hbody

/-- All long-header method errors, with the model preserving their precedence. -/
theorem heapString_long_error [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (field tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hw : field.length = heapLongWidth first) (hz : field.head? ≠ some 0)
    (he : bigEndian field < 56 ∨ tail.length < bigEndian field ∨ 248 ≤ first.toNat) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: (field ++ tail)))
          (first :: (field ++ tail)) initial 1 (decodeStringResult (first :: (field ++ tail))))) := by
  let index := if bigEndian field < 56 then 4 else if tail.length < bigEndian field then 2 else 7
  have hi : index < 10 := by
    dsimp only [index]
    split
    · decide
    · split <;> decide
  apply heapString_error_placed h _ initial index hi
  · have hd := heapString_long_header_model first field tail hp hw hz
    by_cases hs : bigEndian field < 56
    · simp only [hs, ite_true] at hd
      rw [heapString_header_error_model _ _ hd]
      simp [index, hs, heapU8ErrorCode, RlpError.code]
    · by_cases ht : tail.length < bigEndian field
      · simp only [hs, ite_false, Nat.not_le.mpr ht] at hd
        rw [heapString_header_error_model _ _ hd]
        simp [index, hs, ht, heapU8ErrorCode, RlpError.code]
      · have hl : 248 ≤ first.toNat := by omega
        simp only [hs, ite_false, Nat.le_of_not_gt ht, ite_true] at hd
        rw [heapString_list_model _ _ _ hd (by simp [hl])]
        simp [index, hs, ht, heapU8ErrorCode]
  · intro svc
    exact heapDecodeStr_svc_long_error svc first field tail hp hw hz he

end CaseStudies.AlloyRlp.Proofs
