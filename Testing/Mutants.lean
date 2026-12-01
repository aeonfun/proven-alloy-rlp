module

import CaseStudies.AlloyRlp.Mutants

namespace CaseStudies.AlloyRlp.Testing.Mutants
open Arm64

-- Independent fixtures for the unchanged reviewed specifications.
example : outputFields [0x81, 0x01] = (0, 0, 0, 2) := by decide
example : scalarFields (decodeExactU64 [0x01, 0x00]) = (0, 0, 0, 7) := by decide
example : outputFields [0x01] = (0, 1, 0, 0) := by decide
example : scalarFields (decodeExactU64 [0x01]) = (1, 0, 1, 0) := by decide

-- The mutants return normally in the actual relational machine semantics.
example : Steps Mutants.Besu.program Mutants.Besu.entryState Mutants.Besu.finalState :=
  Mutants.Besu.execution
example : Returned Mutants.Erigon.entryState Mutants.Erigon.finalState :=
  Mutants.Erigon.returned

-- This is the original header contract, not a mutated or weakened specification.
example : ¬ subroutine_ok Mutants.Besu.program
    (Mutants.Besu.program.fnAddr "rlp_header_decode")
    (headerDecodeSpec Mutants.Besu.input) := Mutants.Besu.not_header_contract

-- Exact-mode success from the unchanged wrapper reports the original length.
example :
    Mutants.Erigon.finalState.mem.readBytes 0x40000 32 =
      (fourWords (1, 0, 2, 0)).map UInt8.toBitVec :=
  Mutants.Erigon.actual_result.2

-- Both mutants' whole 32-byte output records contradict the unchanged specs.
example :
    Mutants.Erigon.finalState.mem.readBytes 0x40000 32 ≠
      (fourWords (scalarFields (decodeExactU64 Mutants.Erigon.input))).map UInt8.toBitVec :=
  Mutants.Erigon.output_record_differs
example :
    Mutants.Besu.finalState.mem.readBytes 0x40000 32 ≠
      (fourWords (outputFields Mutants.Besu.input)).map UInt8.toBitVec :=
  Mutants.Besu.output_record_differs

-- The two weakened decoders the mutants implement produce exactly the machine
-- output, and the unchanged reviewed specs separate each from its mutant.
example :
    scalarFields (Mutants.Erigon.decodeLooseExactU64 Mutants.Erigon.input) = (1, 0, 2, 0) :=
  Mutants.Erigon.loose_matches_mutant
example :
    scalarFields (Mutants.Erigon.decodeLooseExactU64 Mutants.Erigon.input) ≠
      scalarFields (decodeExactU64 Mutants.Erigon.input) :=
  Mutants.Erigon.spec_separates
example :
    Mutants.Besu.outputFieldsOf
      (Mutants.Besu.decodeHeaderLooseSingleByte Mutants.Besu.input) = (0, 1, 1, 0) :=
  Mutants.Besu.loose_matches_mutant
example :
    Mutants.Besu.outputFieldsOf
      (Mutants.Besu.decodeHeaderLooseSingleByte Mutants.Besu.input) ≠
      outputFields Mutants.Besu.input :=
  Mutants.Besu.spec_separates

end CaseStudies.AlloyRlp.Testing.Mutants
