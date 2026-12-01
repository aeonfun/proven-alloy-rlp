module

public import CaseStudies.AlloyRlp.Mutants.Besu.Generated.BesuPlacedObj
public import CaseStudies.AlloyRlp.Spec.Contracts
public import ProofLib.Disproof
public import ProofLib.Simulation

@[expose] public section
namespace CaseStudies.AlloyRlp.Mutants.Besu
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof

set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

def placement : Placement := { base := 0x10000, ρ := fun _ => 0x50000 }
def program : Program := besuLib.program placement
def input : List UInt8 := [0x81, 0x01]
def regions : List DisproofRegion :=
  [.roBytes 0x30000 (input.map UInt8.toBitVec), .rwRegion 0x40000 32]
def entryState : State :=
  mkDisproofState program (program.fnAddr "rlp_header_decode")
    (regs := [(.x0, 0x30000), (.x1, 2), (.x2, 0x40000)]) (rs := regions)
def finalState : State :=
  execUntilPC 100 program (entryState.readReg64 .lr) entryState

theorem placement_valid : besuLib.Placeable placement := by
  refine {
    text := ?_
    data_nodup := by decide
    data_ok := by decide
    data_relocs_ok := by simp [besuLib, besuData] }
  refine {
    align_pos := by decide
    base_aligned := by decide
    no_wrap := by decide
    len_aligned := by decide
    relocs_nodup := by decide
    relocs_ok := by simp [besuLib, besuText]
    relaxed_ok := ?_
    symbols_ok := by decide
    externs_ok := by decide }
  intro off r h
  simp [CodeBlock.relaxedAt, placement] at h

theorem hooks_none (pc : BitVec 64) : program.externAt? pc = none := by
  simp [program, PlacedLib.program, besuLib, besuText,
    Program.externAt?, Program.hookAtOff?, List.findSome?]

theorem execution : Steps program entryState finalState := by
  apply execUntilPC_steps
  intro pc f s h
  rw [hooks_none] at h
  cases h

theorem entry_valid : AapcsEntry entryState (program.fnAddr "rlp_header_decode") :=
  mkDisproofState_aapcsEntry _ _ (regs := _) (rs := regions)

theorem code_loaded : program.CodeLoaded entryState.mem :=
  mkDisproofState_codeLoaded _ _ (regs := _) (rs := regions)

theorem input_loaded :
    entryState.mem.readBytes 0x30000 2 = input.map UInt8.toBitVec ∧
    entryState.readReg64 .x0 = 0x30000 ∧
    entryState.readReg64 .x1 = 2 ∧ entryState.readReg64 .x2 = 0x40000 := by
  decide +kernel

theorem pre_satisfied :
    entryState.mem ⊨ (headerDecodeSpec input).pre (0x30000, 0x40000) entryState ∗
      SepProp.emp := by
  rw [sepConj_emp]
  unfold headerDecodeSpec
  rw [satisfies_pure_sepConj]
  refine ⟨?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩
  · exact mkDisproofState_satisfies _ _ (regs := _) (rs := regions)
theorem spec_rejects : outputFields input = (0, 0, 0, 2) := by decide

/-- The wrapper record for an arbitrary header decode; the same shape as
`outputFields`, but also usable on the weakened decoder below. -/
def outputFieldsOf (r : Except RlpError (Header × Nat)) : Nat × Nat × Nat × Nat :=
  match r with
  | .ok (h, consumed) => (if h.list then 1 else 0, h.payloadLength, consumed, 0)
  | .error e => (0, 0, 0, e.code)

/-- The weakened decoder the mutant implements: `Header::decode` that skips the
single-byte canonical-form check for prefix `0x81`, so `81 01` is a valid
one-byte string header rather than `NonCanonicalSingleByte`. -/
def decodeHeaderLooseSingleByte (bytes : List UInt8) : Except RlpError (Header × Nat) :=
  match bytes with
  | [] => .error .inputTooShort
  | first :: tail =>
    let p := first.toNat
    if p < 128 then .ok (⟨false, 1⟩, 0)
    else if p ≤ 183 then explicitHeader bytes false (p - 128) 1
    else if 192 ≤ p ∧ p ≤ 247 then explicitHeader bytes true (p - 192) 1
    else decodeHeader bytes

/-- The weakened decoder's record is exactly what the mutant machine code wrote,
so the mutant is the weakened decoder and not merely "some wrong program". -/
theorem loose_matches_mutant :
    outputFieldsOf (decodeHeaderLooseSingleByte input) = (0, 1, 1, 0) := by decide

/-- The reviewed spec is strict enough to separate the two decoders on this one
input, so it is no weaker than "reject the Besu mutant". -/
theorem spec_separates :
    outputFieldsOf (decodeHeaderLooseSingleByte input) ≠ outputFields input := by decide

/-- The reviewed specification's whole 32-byte output record for `81 01`. -/
theorem spec_record :
    (fourWords (outputFields input)).map UInt8.toBitVec =
      (fourWords (0, 0, 0, 2)).map UInt8.toBitVec := by
  rw [spec_rejects]

theorem returned : Returned entryState finalState := by
  unfold Returned
  decide +kernel

theorem actual_result :
    finalState.readReg64 .x0 = 0 ∧
    finalState.mem.readBytes 0x40000 32 = (fourWords (0, 1, 1, 0)).map UInt8.toBitVec := by
  decide +kernel

/-- Concrete execution of the exported mutant machine code returns success on
`81 01`, contradicting the unchanged reviewed header specification. -/
theorem violates_spec :
    Steps program entryState finalState ∧ Returned entryState finalState ∧
    finalState.readReg64 .x0 ≠ BitVec.ofNat 64 (outputFields input).2.2.2 := by
  refine ⟨execution, returned, ?_⟩
  rw [actual_result.1, spec_rejects]
  decide

/-- The mutant's actual 32-byte output record also differs from the reviewed one:
it reports a one-byte string header with one consumed byte and no error, where the
specification requires error 2 and a zero record. -/
theorem output_record_differs :
    finalState.mem.readBytes 0x40000 32 ≠
      (fourWords (outputFields input)).map UInt8.toBitVec := by
  rw [actual_result.2, spec_record]
  decide

theorem counterexample :
    AapcsEntry entryState (program.fnAddr "rlp_header_decode") ∧
    program.CodeLoaded entryState.mem ∧
    entryState.mem.readBytes 0x30000 2 = input.map UInt8.toBitVec ∧
    Steps program entryState finalState ∧ Returned entryState finalState ∧
    finalState.readReg64 .x0 ≠ BitVec.ofNat 64 (outputFields input).2.2.2 ∧
    finalState.mem.readBytes 0x40000 32 ≠
      (fourWords (outputFields input)).map UInt8.toBitVec := by
  obtain ⟨hsteps, hret, hx0⟩ := violates_spec
  exact ⟨entry_valid, code_loaded, input_loaded.1, hsteps, hret, hx0, output_record_differs⟩

/-- The concrete witness also refutes the original, unmodified subroutine
contract, including its read-only input and output-memory precondition. -/
theorem not_header_contract :
    ¬ subroutine_ok program (program.fnAddr "rlp_header_decode") (headerDecodeSpec input) := by
  intro h
  apply not_safe_subroutine_ok_of_post_false (0x30000, 0x40000) SepProp.emp
    entry_valid code_loaded pre_satisfied execution returned ?_ ?_ h.to_safe
  · intro hp
    rw [sepConj_emp] at hp
    change finalState.mem ⊨
      ⌜finalState.readReg64 .x0 = BitVec.ofNat 64 (outputFields input).2.2.2 ∧ NonHeapProcPreserved entryState finalState⌝ ∗ _ at hp
    exact violates_spec.2.2 ((satisfies_pure_sepConj _ _ _).mp hp).1.1
  · apply HaltsAtReturn.of_unaligned (hooks_none _)
    decide

end CaseStudies.AlloyRlp.Mutants.Besu
