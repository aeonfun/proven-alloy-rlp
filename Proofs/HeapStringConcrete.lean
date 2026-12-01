module

public import CaseStudies.AlloyRlp.Proofs.HeapStringAssembly

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every input follows a checked method path and a complete wrapper proof.
The only allocator hypothesis is the reviewed bundle at the real interface. -/
theorem heapString_concrete_placed [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface heapMpl)
    (bytes initial : List UInt8) :
    let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))) := by
  let h : HeapContext := { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
  cases bytes with
  | nil => exact heapString_empty h initial
  | cons first tail =>
    have hu : first.toNat < 256 := first.toBitVec.isLt
    by_cases h1 : first.toNat < 128
    · exact heapString_parsed_header ctx hAlloc (first :: tail) initial ⟨false, 1⟩ 0
        (by simp [decodeHeader, h1]) rfl (by decide)
        (fun svc => heapDecodeStr_svc_literal svc first tail h1)
    by_cases h2 : first.toNat ≤ 183
    · by_cases hz : first.toNat = 128
      · have heq : first = 128 := UInt8.toNat_inj.mp hz
        subst first
        exact heapString_empty_payload h tail initial
      by_cases hone : first.toNat = 129
      · have heq : first = 129 := UInt8.toNat_inj.mp hone
        subst first
        cases tail with
        | nil => exact heapString_81_empty h initial
        | cons second rest =>
          by_cases hs : second.toNat < 128
          · exact heapString_81_noncanonical h second rest initial hs
          · exact heapString_parsed_header ctx hAlloc (129 :: second :: rest) initial ⟨false, 1⟩ 1
              (by simp [decodeHeader, explicitHeader, hs]) rfl (by decide)
              (fun svc => heapDecodeStr_svc_81_payload svc second rest (by omega))
      by_cases hf : first.toNat - 128 ≤ tail.length
      · have hfull : 1 + (first.toNat - 128) ≤ (first :: tail).length := by
          simp only [List.length_cons]
          omega
        simp only [List.length_cons] at hfull
        exact heapString_parsed_header ctx hAlloc (first :: tail) initial
          ⟨false, first.toNat - 128⟩ 1
          (by simp [decodeHeader, explicitHeader, h1, h2, show first.toNat - 128 ≠ 1 by omega, hfull])
          rfl (by dsimp; omega)
          (fun svc => heapDecodeStr_svc_shortString svc first tail (by omega) (by omega) hf)
      · exact heapString_shortString_truncated h first tail initial (by omega) (by omega)
    by_cases h3 : 192 ≤ first.toNat ∧ first.toNat ≤ 247
    · exact heapString_shortLists h first tail initial h3
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
    have hwbound := heapLongWidth_bounds first hp
    by_cases htr : tail.length < heapLongWidth first
    · exact heapString_long_truncated h first tail initial hp htr
    let field := tail.take (heapLongWidth first)
    let rest := tail.drop (heapLongWidth first)
    have hw : field.length = heapLongWidth first := by simp only [field, List.length_take]; omega
    have hsplit : field ++ rest = tail := List.take_append_drop _ _
    by_cases hz : field.head? = some 0
    · cases tail with
      | nil => simp at htr; omega
      | cons second suffix =>
        have hsecond : second = 0 := by
          cases he : heapLongWidth first with
          | zero => omega
          | succ k => simpa [field, he] using hz
        subst second
        exact heapString_long_zero h first suffix initial hp (by simp only [List.length_cons] at htr; omega)
    · rw [← hsplit]
      by_cases he : bigEndian field < 56 ∨ rest.length < bigEndian field ∨ 248 ≤ first.toNat
      · exact heapString_long_error h first field rest initial hp hw hz he
      · have hs : 184 ≤ first.toNat ∧ first.toNat ≤ 191 := by omega
        have hlarge : 56 ≤ bigEndian field := by omega
        have hfit : bigEndian field ≤ rest.length := by omega
        have hd := heapString_long_header_model first field rest hp hw hz
        simp only [show ¬bigEndian field < 56 by omega, hfit, ite_false, ite_true,
          show ¬248 ≤ first.toNat by omega, decide_false] at hd
        exact heapString_parsed_header ctx hAlloc (first :: (field ++ rest)) initial
          ⟨false, bigEndian field⟩ (1 + field.length) hd rfl (by dsimp; omega)
          (fun svc => heapDecodeStr_svc_long_parsed svc first field rest hs hw hz hlarge hfit)

/-- Placement-generic String export against the unchanged reviewed heap contract. -/
theorem heapString_concrete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface mpl)
    (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_string"
      (fun mpl => heapCallSpec mpl { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes)) := by
  refine ⟨by decide, 10, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapString_concrete_placed ctx (hAlloc mpl hpl) bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_string" = heapPl10.base := by
    have hl : lookupBlockSym "rlp_decode_string" alloyRlpHeapMultiLib.blocks = some (10, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hl, heapPl10, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC10.rebase heapPl10.base (fun _ => none)) heapPl10.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC10_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
