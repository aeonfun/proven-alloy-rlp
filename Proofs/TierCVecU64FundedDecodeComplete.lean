module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedDecodeAllSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedDecodeError
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeHeaderError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- All-input execution of the original Tier C u64-vector decoder against
exactly the unchanged reviewed pre and return post. All header/scalar paths,
directly funded real growth, cleanup and both complete ABI returns are
composed. This proves the reviewed total-return outcome for every input. -/
theorem tierCVecU64_decode_all_funded_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      := by
  cases hh : decodeHeader bytes with
  | error e =>
    have he : decodeBytesList bytes = .error (.header e) := by
      simp [decodeBytesList, decodeBytes, hh, Except.mapError, Except.bind, Bind.bind]
    exact SepWP.mono (tierCVecU64_decode_header_error_reviewed h s0 m bytes initial
      (.header e) he hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
  | ok pair =>
    rcases pair with ⟨header, off⟩
    cases hl : header.list with
    | false =>
      have he : decodeBytesList bytes = .error .unexpectedString := by
        simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
      exact SepWP.mono (tierCVecU64_decode_header_error_reviewed h s0 m bytes initial
        .unexpectedString he hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
    | true =>
      cases hi : decodeUIntItems 8 ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength) with
      | error e =>
        exact tierCVecU64_decode_error_funded_post hAlloc h s0 m bytes initial header off e hh hl hi
          hpc hrun hsp hcl
      | ok values =>
        have hs : decodeBytesList bytes = .ok
            ((bytes.drop off).take header.payloadLength, off + header.payloadLength) := by
          simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
        have ho : decodeVecU64 bytes = .ok (values, off + header.payloadLength) := by
          simp only [decodeVecU64, decodeUIntList, hs, Except.bind, Bind.bind, hi]
        exact tierCVecU64_decode_all_success_funded_post h s0 m bytes initial values
          (off + header.payloadLength) ho hpc hrun hsp hcl

end CaseStudies.AlloyRlp.Proofs
