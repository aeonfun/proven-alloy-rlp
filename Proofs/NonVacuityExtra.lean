module

public import CaseStudies.AlloyRlp.Theorems.Top
public import CaseStudies.AlloyRlp.Theorems.RlpNext
public import CaseStudies.AlloyRlp.Proofs.NonVacuityPureModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Witnesses
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof
open NonVacuity
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace NonVacuity

def headerPlacement : Placement := { base := 0x100000#64, ρ := fun _ => 0#64 }

private theorem header_placeable : alloyRlpHeaderLib.Placeable headerPlacement := by
  refine ⟨CodeBlock.placeable_of_checkPlaceable (by decide +kernel), by decide +kernel, ?_, ?_⟩
  · intro d hd; simp [alloyRlpHeaderLib, alloyRlpHeaderData] at hd
  · intro d hd; simp [alloyRlpHeaderLib, alloyRlpHeaderData] at hd

def headerRegions (bytes : List UInt8) : List DisproofRegion :=
  [.roBytes modelCall.input (bytes.map UInt8.toBitVec), .rwRegion modelCall.output 32]

private theorem headerWitness (bytes : List UInt8)
    (hl : DisproofRegionsValidB 0x100000#64 356 (headerRegions bytes) = true)
    (hb : bytes.length < 2^64 ∧ modelCall.input.toNat + bytes.length ≤ 2^64) :
    ProgramWitness (alloyRlpHeaderLib.program headerPlacement)
      (alloyRlpHeaderLib.fnAddr headerPlacement "rlp_header_decode")
      (headerDecodeSpec bytes) (modelCall.input, modelCall.output) := by
  let prog := alloyRlpHeaderLib.program headerPlacement
  let m := buildDisproofMem prog ((headerRegions bytes).map DisproofRegion.toSpec)
  let s := modelState m (alloyRlpHeaderLib.fnAddr headerPlacement "rlp_header_decode")
    (decoderArgs bytes modelCall)
  have hm : m ⊨ inputBytes modelCall.input bytes ∗ memRegion modelCall.output 32 :=
    buildDisproofMem_satisfies prog (headerRegions bytes) rfl rfl hl
  refine ⟨s, ⟨rfl, rfl, ?_⟩, buildDisproofMem_codeLoaded_of_valid prog _ rfl rfl hl, ?_⟩
  · change (modelState Memory.empty 0#64 []).spAligned = true
    decide +kernel
  · rw [headerDecodeSpec, satisfies_pure_sepConj]
    refine ⟨?_, hm⟩
    have ha := modelState_args m (alloyRlpHeaderLib.fnAddr headerPlacement "rlp_header_decode") (decoderArgs bytes modelCall) (by
      unfold ArgsFit decoderArgs modelState State.readReg64 RegFile.read
      simp [List.find?, Reg.x0, Reg.x1, Reg.x2, BEq.beq, instBEqReg.beq])
    exact ⟨ha (.x0, modelCall.input) (by simp [decoderArgs]),
      ha (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs]),
      ha (.x2, modelCall.output) (by simp [decoderArgs]),
      hb.1, hb.2, by decide⟩

def cursorCall : CursorCallMemory :=
  { input := modelCall.input, output := modelCall.output + 16#64, sp := modelSp,
    cursor := modelCall.output, pointer := modelCall.input }

def cursorInitial : List UInt8 := rlpCursorRecord modelCall.input.toNat 1 ++ List.replicate 32 0

private theorem cursorWitness :
    CallWitness alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_get_next_u64"
      (rlpNextSpec (purePlacement alloyRlpTierCMultiLib) [1] (List.replicate 32 0)) cursorCall := by
  have hl : PureLayout alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) [1] cursorInitial := by
    decide +kernel
  obtain ⟨m, hcl, hm, _⟩ := pure_memory _ _ [1] cursorInitial hl
  let args : List (Reg × BitVec 64) := [(.x0, cursorCall.cursor), (.x1, cursorCall.output)]
  let s := modelState m (alloyRlpTierCMultiLib.fnAddr (purePlacement alloyRlpTierCMultiLib) "rlp_get_next_u64") args
  refine ⟨s, MultiPlacedLib.placeable_of_checkPlaceable (by decide +kernel), hcl,
    ⟨rfl, rfl, ?_⟩, ?_⟩
  · change (modelState Memory.empty 0#64 []).spAligned = true
    decide +kernel
  · rw [rlpNextSpec, satisfies_pure_sepConj]
    refine ⟨?_, ?_⟩
    · change (modelState Memory.empty 0#64 args).readReg64 .x0 = cursorCall.cursor ∧
        (modelState Memory.empty 0#64 args).readReg64 .x1 = cursorCall.output ∧
        modelSp = cursorCall.sp ∧ scratchBytes ≤ cursorCall.sp.toNat ∧
        cursorCall.cursor ≠ 0#64 ∧ cursorCall.output ≠ 0#64 ∧
        [1].length < 2^63 ∧ cursorCall.pointer.toNat + [1].length ≤ 2^64 ∧
        cursorCall.cursor.toNat + 16 ≤ 2^64 ∧ cursorCall.cursor.toNat % 8 = 0 ∧
        cursorCall.output.toNat + 32 ≤ 2^64 ∧ cursorCall.output.toNat % 8 = 0 ∧
        (List.replicate 32 (0 : UInt8)).length = 32
      decide +kernel
    · have hlength (p n : Nat) : (rlpCursorRecord p n).length = 16 := by
        simp [rlpCursorRecord, wordLE]
      simpa only [pureCallerData, pureLibraryData, cursorInitial, List.map_append,
        pointsToBytes_append, List.length_map, hlength, List.length_cons, List.length_nil,
        cursorCall, modelCall, modelState, scratchBytes, s, sepConj_assoc] using hm

end NonVacuity

open CaseStudies.AlloyRlp.Witnesses.NonVacuity

theorem headerDecode_correct_nonvacuous :
    alloyRlpHeaderLib.Placeable headerPlacement ∧
    ProgramExercised (alloyRlpHeaderLib.program headerPlacement)
      (alloyRlpHeaderLib.fnAddr headerPlacement "rlp_header_decode")
      (headerDecodeSpec [0xc1, 0x01]) (modelCall.input, modelCall.output) :=
  ⟨NonVacuity.header_placeable,
    (headerWitness [0xc1, 0x01] (by decide +kernel) (by decide +kernel)).exercise
      ((headerDecode_correct [0xc1, 0x01]).2 headerPlacement NonVacuity.header_placeable)⟩

theorem headerDecodeEmpty_correct_nonvacuous :
    alloyRlpHeaderLib.Placeable headerPlacement ∧
    ProgramExercised (alloyRlpHeaderLib.program headerPlacement)
      (alloyRlpHeaderLib.fnAddr headerPlacement "rlp_header_decode")
      (headerDecodeSpec []) (modelCall.input, modelCall.output) :=
  ⟨NonVacuity.header_placeable,
    (headerWitness [] (by decide +kernel) (by decide +kernel)).exercise
      (headerDecodeEmpty_correct.2 headerPlacement NonVacuity.header_placeable)⟩

theorem rlpGetNextU64_correct_nonvacuous :
    CallExercised alloyRlpTierCMultiLib (purePlacement alloyRlpTierCMultiLib) "rlp_get_next_u64"
      (rlpNextSpec (purePlacement alloyRlpTierCMultiLib) [1] (List.replicate 32 0)) cursorCall :=
  NonVacuity.cursorWitness.exercise (rlpGetNextU64_correct [1] (List.replicate 32 0))

end CaseStudies.AlloyRlp.Witnesses
