module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawListErrorContract
public import CaseStudies.AlloyRlp.Proofs.HeaderRawHeaderOnly

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Every shallow partition error is an immediate-header error. -/
theorem raw_spans_error_header (fuel offset : Nat) (bytes : List UInt8) (err : DecodeError)
    (he : rawItemSpans fuel offset bytes = .error err) : ∃ e, err = .header e := by
  induction fuel generalizing offset bytes with
  | zero =>
    cases bytes with
    | nil => simp [rawItemSpans] at he
    | cons first tail =>
      have heq : err = .header .inputTooShort := by simpa [rawItemSpans] using he.symm
      exact ⟨_, heq⟩
  | succ fuel ih =>
    cases bytes with
    | nil => simp [rawItemSpans] at he
    | cons first tail =>
      cases hd : decodeHeader (first :: tail) with
      | error e =>
        have heq : err = .header e := by
          simpa [rawItemSpans, hd, Except.mapError, Except.bind, Bind.bind] using he.symm
        exact ⟨_, heq⟩
      | ok result =>
        rcases result with ⟨header, off⟩
        cases ht : rawItemSpans fuel (offset + (off + header.payloadLength))
            ((first :: tail).drop (off + header.payloadLength)) with
        | error e =>
          have heq : err = e := by
            simpa [rawItemSpans, hd, ht, Except.mapError, Except.bind, Bind.bind] using he.symm
          subst e
          exact ih _ _ ht
        | ok spans => simp [rawItemSpans, hd, ht, Except.mapError, Except.bind, Bind.bind] at he

/-- Every error input satisfies the unchanged reviewed machine contract.
This is a branch of the eventual all-input theorem, not its public export;
successful nonempty lists still require allocation/copy/free composition. -/
theorem raw_all_errors_placed [RlpRawPlaced] (h : HeapContext) (bytes initial : List UInt8)
    (herr : (decodeRawResult bytes).error ≠ 0) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h bytes initial (decodeRawResult bytes))) := by
  cases ho : decodeHeader bytes with
  | error e =>
    apply raw_headerOnly_placed h bytes initial
    intro header off hh
    rw [ho] at hh
    contradiction
  | ok result =>
    rcases result with ⟨header, off⟩
    by_cases hl : header.list = true
    · by_cases hz : header.payloadLength = 0
      · apply raw_headerOnly_placed h bytes initial
        intro header' off' hh hl'
        rw [ho] at hh
        have heq := Except.ok.inj hh
        have heq' := Prod.mk.inj heq
        rcases heq' with ⟨rfl, rfl⟩
        exact hz
      · have hn : 0 < header.payloadLength := by omega
        cases hs : rawItemSpans header.payloadLength off
            ((bytes.drop off).take header.payloadLength) with
        | error err =>
          obtain ⟨e, rfl⟩ := raw_spans_error_header _ _ _ err hs
          exact raw_malformed_list_placed h bytes initial header off e ho hl hn hs
        | ok spans =>
          have hm := raw_list bytes header off spans ho hl hs
          rw [hm] at herr
          contradiction
    · apply raw_headerOnly_placed h bytes initial
      intro header' off' hh hl'
      rw [ho] at hh
      have heq := Except.ok.inj hh
      have heq' := Prod.mk.inj heq
      rcases heq' with ⟨rfl, rfl⟩
      contradiction

/-- Placement-generic all-errors branch, with no allocator assumption. -/
theorem raw_all_errors (h : HeapContext) (bytes initial : List UInt8)
    (herr : (decodeRawResult bytes).error ≠ 0) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawSpec mpl h bytes initial (decodeRawResult bytes)) := by
  refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpRawPlaced := ⟨mpl, hpl⟩
  have ht := raw_all_errors_placed h bytes initial herr
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_header_decode_raw" = rawPl16.base := by
    have hlook : lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks = some (16, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rawPl16, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none)) rawPl16.base
    (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
      (rawSpec rawMpl h bytes initial (decodeRawResult bytes)))
  simpa only [Program.fnAddr_rebase, rawPC16_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs.Raw
