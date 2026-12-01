module

public import CaseStudies.AlloyRlp.Mutants.Erigon.Generated.ErigonPlacedObj
public import CaseStudies.AlloyRlp.Spec.Contracts
public import ProofLib.Disproof
public import ProofLib.Simulation

@[expose] public section
namespace CaseStudies.AlloyRlp.Mutants.Erigon
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof

set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

def placement : Placement :=
  { base := 0x10000
    ρ := fun name =>
      if name == "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_bool" then 0x50000
      else if name == "alloy_rlp_verified:.rodata..Lswitch.table.rlp_decode_u8" then 0x51000
      else if name == "memcpy" then 0x60000
      else if name == "_RNvCs7GTfafzVLgm_5bytes13panic_advance" then 0x61000
      else 0x62000 }
def program : Program := erigonLib.program placement
def input : List UInt8 := [0x01, 0x00]
def regions : List DisproofRegion :=
  [.roBytes 0x30000 (input.map UInt8.toBitVec), .rwRegion 0x40000 32,
   .rwRegion 0x70000 4096, .roBytes 0x50000 erigonPlacedData0,
   .roBytes 0x51000 erigonPlacedData1]
def entryState : State :=
  mkDisproofState program (program.fnAddr "rlp_decode_exact_u64") (sp0 := 0x71000)
    (regs := [(.x0, 0x30000), (.x1, 2), (.x2, 0x40000)]) (rs := regions)
def finalState : State :=
  execUntilPC 100 program (entryState.readReg64 .lr) entryState

theorem placement_valid : erigonLib.Placeable placement := by
  refine {
    text := ?_
    data_nodup := by decide
    data_ok := by decide
    data_relocs_ok := by simp [erigonLib, erigonData] }
  refine {
    align_pos := by decide
    base_aligned := by decide
    no_wrap := by decide
    len_aligned := by decide
    relocs_nodup := by decide
    relocs_ok := by
      -- `relocInRange` is a `Prop`-valued match on the relocation kind, so instance
      -- search cannot decide it: unfold it, then decide each relocation separately.
      simp only [erigonLib, erigonText, List.mem_cons, or_imp, forall_and, forall_eq]
      repeat' apply And.intro
      all_goals
        first
          | (unfold CodeBlock.relocInRange CodeRelocInRange BranchInRange AdrpInRange AdrInRange
              Lo12Aligned Imm19InRange TstBr14InRange Prel32InRange
              ; decide)
          | decide
          | simp
    relaxed_ok := ?_
    symbols_ok := by decide
    externs_ok := by decide }
  intro off r h
  simp [CodeBlock.relaxedAt, placement] at h

theorem hooks_none (pc : BitVec 64) : program.externAt? pc = none := by
  simp [program, PlacedLib.program, erigonLib, erigonText,
    Program.externAt?, Program.hookAtOff?, List.findSome?]

theorem execution : Steps program entryState finalState := by
  apply execUntilPC_steps
  intro pc f s h
  rw [hooks_none] at h
  cases h

theorem entry_valid : AapcsEntry entryState (program.fnAddr "rlp_decode_exact_u64") :=
  mkDisproofState_aapcsEntry _ _ (sp0 := 0x71000) (regs := _) (rs := regions)

theorem code_loaded : program.CodeLoaded entryState.mem :=
  mkDisproofState_codeLoaded _ _ (sp0 := 0x71000) (regs := _) (rs := regions)

theorem input_loaded :
    entryState.mem.readBytes 0x30000 2 = input.map UInt8.toBitVec ∧
    entryState.readReg64 .x0 = 0x30000 ∧
    entryState.readReg64 .x1 = 2 ∧ entryState.readReg64 .x2 = 0x40000 := by
  decide +kernel

theorem spec_rejects : scalarFields (decodeExactU64 input) = (0, 0, 0, 7) := by decide

/-- The weakened decoder the mutant implements: `decode_exact` that skips its
trailing-input check, so a successful decode reports the whole input length. -/
def decodeLooseExactU64 (bytes : List UInt8) : DecodeResult Nat :=
  (decodeU64 bytes).map fun (v, _) => (v, bytes.length)

/-- The weakened decoder's record is exactly what the mutant machine code wrote,
so the mutant is the weakened decoder and not merely "some wrong program". -/
theorem loose_matches_mutant :
    scalarFields (decodeLooseExactU64 input) = (1, 0, 2, 0) := by decide

/-- The reviewed spec is strict enough to separate the two: the weakened
decoder's record is NOT the reviewed spec's record for the same input. -/
theorem spec_separates :
    scalarFields (decodeLooseExactU64 input) ≠ scalarFields (decodeExactU64 input) := by
  decide

/-- The reviewed specification's whole 32-byte output record for `01 00`. -/
theorem spec_record :
    (fourWords (scalarFields (decodeExactU64 input))).map UInt8.toBitVec =
      (fourWords (0, 0, 0, 7)).map UInt8.toBitVec := by
  rw [spec_rejects]

theorem returned : Returned entryState finalState := by
  unfold Returned
  decide +kernel

theorem actual_result :
    finalState.readReg64 .x0 = 0 ∧
    finalState.mem.readBytes 0x40000 32 = (fourWords (1, 0, 2, 0)).map UInt8.toBitVec := by
  decide +kernel

/-- The original wrapper reports the whole input length on exact-mode success.
With the dependency's residual-byte check removed, `01 00` is accepted, whereas
the unchanged reviewed exact-u64 specification requires error 7. -/
theorem violates_spec :
    Steps program entryState finalState ∧ Returned entryState finalState ∧
    finalState.readReg64 .x0 ≠
      BitVec.ofNat 64 (scalarFields (decodeExactU64 input)).2.2.2 := by
  refine ⟨execution, returned, ?_⟩
  rw [actual_result.1, spec_rejects]
  decide

/-- The mutant's actual 32-byte output record differs from the one the unchanged
reviewed specification requires: it reports a successful decode of `1` with all two
bytes consumed, where the specification requires error 7 and a zero record. -/
theorem output_record_differs :
    finalState.mem.readBytes 0x40000 32 ≠
      (fourWords (scalarFields (decodeExactU64 input))).map UInt8.toBitVec := by
  rw [actual_result.2, spec_record]
  decide

theorem counterexample :
    AapcsEntry entryState (program.fnAddr "rlp_decode_exact_u64") ∧
    program.CodeLoaded entryState.mem ∧
    entryState.mem.readBytes 0x30000 2 = input.map UInt8.toBitVec ∧
    Steps program entryState finalState ∧ Returned entryState finalState ∧
    finalState.readReg64 .x0 ≠
      BitVec.ofNat 64 (scalarFields (decodeExactU64 input)).2.2.2 ∧
    finalState.mem.readBytes 0x40000 32 ≠
      (fourWords (scalarFields (decodeExactU64 input))).map UInt8.toBitVec := by
  obtain ⟨hsteps, hret, hx0⟩ := violates_spec
  exact ⟨entry_valid, code_loaded, input_loaded.1, hsteps, hret, hx0, output_record_differs⟩

end CaseStudies.AlloyRlp.Mutants.Erigon
