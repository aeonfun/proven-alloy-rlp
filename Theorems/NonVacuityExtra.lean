module

public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.NonVacuityExtra

/-! Concrete non-vacuity certificates. Local `let` bindings spell out the
witnesses without introducing new specification constants. The corresponding
construction proofs live in Proofs; each alias is checked against this full
statement by Lean and by the unchanged strict statement-closure audit. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

theorem headerDecode_correct_nonvacuous :
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    let placement : Placement := { base := 0x100000#64, ρ := fun x => 0#64 };
    alloyRlpHeaderLib.Placeable placement ∧
      ∃ s sf,
        AapcsEntry s (alloyRlpHeaderLib.fnAddr placement "rlp_header_decode") ∧
          (alloyRlpHeaderLib.program placement).CodeLoaded s.mem ∧
            s.mem ⊨ (headerDecodeSpec [0xc1, 0x01]).pre (call.input, call.output) s ∧
              Steps (alloyRlpHeaderLib.program placement) s sf ∧
                SubroutineOutcome (headerDecodeSpec [0xc1, 0x01]) (call.input, call.output) emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecode_correct_nonvacuous

theorem headerDecodeEmpty_correct_nonvacuous :
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    let placement : Placement := { base := 0x100000#64, ρ := fun x => 0#64 };
    alloyRlpHeaderLib.Placeable placement ∧
      ∃ s sf,
        AapcsEntry s (alloyRlpHeaderLib.fnAddr placement "rlp_header_decode") ∧
          (alloyRlpHeaderLib.program placement).CodeLoaded s.mem ∧
            s.mem ⊨ (headerDecodeSpec []).pre (call.input, call.output) s ∧
              Steps (alloyRlpHeaderLib.program placement) s sf ∧
                SubroutineOutcome (headerDecodeSpec []) (call.input, call.output) emp s sf
    := CaseStudies.AlloyRlp.Witnesses.headerDecodeEmpty_correct_nonvacuous

theorem rlpGetNextU64_correct_nonvacuous :
    let placement : MultiPlacedLib → MultiPlacement := fun lib =>
      { base := fun i => BitVec.ofNat 64 (1048576 + i * 65536),
        ρ := fun s =>
          BitVec.ofNat 64 (16777216 + List.idxOf s (List.map (fun x => x.sym) lib.data) * 65536) };
    let call : CallMemory := { input := 0x3001000#64, output := 0x3002000#64, sp := 0x2000000#64 };
    let call : CursorCallMemory :=
      { input := call.input, output := call.output + 16#64, sp := 0x2000000#64, cursor := call.output,
        pointer := call.input };
    ∃ s sf i off,
      lookupBlockSym "rlp_get_next_u64" alloyRlpTierCMultiLib.blocks = some (i, off) ∧
        alloyRlpTierCMultiLib.Placeable (placement alloyRlpTierCMultiLib) ∧
          alloyRlpTierCMultiLib.CodeLoaded (placement alloyRlpTierCMultiLib) s.mem ∧
            AapcsEntry s
                (alloyRlpTierCMultiLib.fnAddr (placement alloyRlpTierCMultiLib) "rlp_get_next_u64") ∧
              s.mem ⊨
                  (rlpNextSpec (placement alloyRlpTierCMultiLib) [1] (List.replicate 32 0)).pre call s ∧
                Steps (alloyRlpTierCMultiLib.blockProgram (placement alloyRlpTierCMultiLib) i) s sf ∧
                  SubroutineOutcome
                    (rlpNextSpec (placement alloyRlpTierCMultiLib) [1] (List.replicate 32 0)) call emp s
                    sf
    := CaseStudies.AlloyRlp.Witnesses.rlpGetNextU64_correct_nonvacuous

end CaseStudies.AlloyRlp
