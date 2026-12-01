module

public import CaseStudies.AlloyRlp.Mutants.VecGrowthLoss.Generated.VecGrowthLossPlacedObj
public import CaseStudies.AlloyRlp.Spec.Contracts
public import CaseStudies.AlloyRlp.Spec.TierCHeap
public import ProofLib.Disproof
public import ProofLib.Simulation

@[expose] public section
namespace CaseStudies.AlloyRlp.Mutants.VecGrowthLoss
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof

set_option maxHeartbeats 10000000
set_option maxRecDepth 200000

/-- Drop an existing element when a full Vec should grow. See the isolated source patch in `mutation-campaign/mutants2`. -/
def placement : Placement :=
  { base := 0x10000, ρ := fun name =>
      if name == "alloy_rlp_verified:.rodata.rlp_decode_append_u64" then 0x80000 else
      if name == "alloy_rlp_verified:.rodata.str1.1+0x0" then 0x81000 else
      if name == "alloy_rlp_verified:.rodata..Lanon.1" then 0x82000 else
      if name == "alloy_rlp_verified:.rodata..Lanon.2" then 0x83000 else
      if name == "alloy_rlp_verified:.rodata..Lswitch.table.rlp_encode_vec_vec_u8" then 0x84000 else
      if name == "alloy_rlp_verified:.rodata.cst32+0x0" then 0x85000 else
      0xa0000 }
def program : Program := vecGrowthLossLib.program placement
def input : List UInt8 := [0xc1, 1]
def initial : List UInt8 := appendRecord 0x60000 1 ⟨[7], 0, 0⟩
def regions : List DisproofRegion :=
  [.roBytes 0x30000 (input.map UInt8.toBitVec),
   .rwBytes 0x40000 (initial.map UInt8.toBitVec),
   .rwRegion 0x70000 4096,
   .rwBytes 0x60000 ((wordLE 7).map UInt8.toBitVec),
   .roBytes 0x80000 (vecGrowthLossLib.patchedData placement (vecGrowthLossData[0]!)),
   .roBytes 0x81000 (vecGrowthLossLib.patchedData placement (vecGrowthLossData[1]!)),
   .roBytes 0x82000 (vecGrowthLossLib.patchedData placement (vecGrowthLossData[2]!)),
   .roBytes 0x83000 (vecGrowthLossLib.patchedData placement (vecGrowthLossData[3]!)),
   .roBytes 0x84000 (vecGrowthLossLib.patchedData placement (vecGrowthLossData[4]!)),
   .roBytes 0x85000 (vecGrowthLossLib.patchedData placement (vecGrowthLossData[5]!))]
def args : List (Reg × BitVec 64) := [(.x0, 0x30000), (.x1, 2), (.x2, 0x40000)]
def entryState : State :=
  mkDisproofState program (program.fnAddr "rlp_decode_append_u64") (sp0 := 0x71000)
    (regs := args) (rs := regions)
def finalState : State :=
  execUntilPC 1000 program (entryState.readReg64 .lr) entryState

def expectedCode : Nat := (decodeAppendU64 [7] input).error
def expectedRecord : List UInt8 := appendRecord 0x60000 1 (decodeAppendU64 [7] input)
def actualRecord : List UInt8 := appendRecord 0x60000 1 ⟨[1], 2, 0⟩

theorem placement_valid : vecGrowthLossLib.Placeable placement := by
  refine {
    text := ?_
    data_nodup := by decide
    data_ok := by decide
    data_relocs_ok := by
      simp [vecGrowthLossLib, vecGrowthLossData, dataRelocWidth]
      all_goals decide }
  refine {
    align_pos := by decide
    base_aligned := by decide
    no_wrap := by decide
    len_aligned := by decide
    relocs_nodup := by decide
    relocs_ok := by
      simp only [vecGrowthLossLib, vecGrowthLossText, List.mem_cons, or_imp, forall_and, forall_eq]
      repeat' apply And.intro
      all_goals
        first
          | (unfold CodeBlock.relocInRange CodeRelocInRange BranchInRange AdrpInRange AdrInRange
              Lo12Aligned Imm19InRange TstBr14InRange Prel32InRange; decide)
          | decide
          | simp
    relaxed_ok := ?_
    symbols_ok := by decide
    externs_ok := by decide }
  intro off r h
  simp [CodeBlock.relaxedAt, placement] at h

theorem hooks_none (pc : BitVec 64) : program.externAt? pc = none := by
  simp [program, PlacedLib.program, vecGrowthLossLib, vecGrowthLossText,
    Program.externAt?, Program.hookAtOff?, List.findSome?]

theorem execution : Steps program entryState finalState := by
  apply execUntilPC_steps
  intro pc f s h
  rw [hooks_none] at h
  cases h

theorem entry_valid : AapcsEntry entryState (program.fnAddr "rlp_decode_append_u64") :=
  mkDisproofState_aapcsEntry _ _ (sp0 := 0x71000) (regs := args) (rs := regions)

theorem code_loaded : program.CodeLoaded entryState.mem :=
  mkDisproofState_codeLoaded _ _ (sp0 := 0x71000) (regs := args) (rs := regions)

/-- All input, writable output, stack scratch and library constants are disjoint
and satisfy their concrete memory assertions at entry. -/
theorem memory_valid : entryState.mem ⊨ DisproofRegion.listToSepProp regions :=
  mkDisproofState_satisfies _ _ (sp0 := 0x71000) (regs := args) (rs := regions)

theorem input_loaded :
    entryState.mem.readBytes 0x30000 input.length = input.map UInt8.toBitVec ∧
    (∀ rv ∈ args, entryState.readReg64 rv.1 = rv.2) ∧
    entryState.mem.readBytes 0x40000 40 = initial.map UInt8.toBitVec := by
  decide +kernel

/-- Concrete execution returns normally and writes the entire output buffer. -/
theorem actual_result :
    Returned entryState finalState ∧
    finalState.readReg64 .x0 = 0 ∧
    finalState.mem.readBytes 0x40000 40 = actualRecord.map UInt8.toBitVec := by
  unfold Returned
  decide +kernel

theorem returned : Returned entryState finalState := actual_result.1

/-- A count-only bug can violate the ABI even when every output byte is correct. -/
theorem spec_separates :
    (0 : BitVec 64) ≠ BitVec.ofNat 64 expectedCode ∨
    actualRecord.map UInt8.toBitVec ≠ expectedRecord.map UInt8.toBitVec := by
  decide

/-- The exported mutant code violates the unchanged reviewed observable result. -/
theorem vecGrowthLoss_violates_spec :
    Steps program entryState finalState ∧ Returned entryState finalState ∧
    (finalState.readReg64 .x0 ≠ BitVec.ofNat 64 expectedCode ∨
     finalState.mem.readBytes 0x40000 40 ≠ expectedRecord.map UInt8.toBitVec) := by
  refine ⟨execution, returned, ?_⟩
  rw [actual_result.2.1, actual_result.2.2]
  exact spec_separates

/-- The reviewed append model requires BOTH old and appended elements, regardless
of the new allocation address or capacity chosen by a correct allocator. -/
theorem reviewed_values : (decodeAppendU64 [7] input).values = [7, 1] := by decide

theorem length_violates_spec :
    finalState.mem.read64 0x40008 ≠
      BitVec.ofNat 64 (decodeAppendU64 [7] input).values.length := by
  have actual : finalState.mem.read64 0x40008 = 1 := by decide +kernel
  rw [actual, reviewed_values]
  decide

/-- Placement, loaded bytes, ABI entry, separated memory and actual Steps are
all included: this witness concerns the generated machine code. -/
theorem counterexample :
    vecGrowthLossLib.Placeable placement ∧
    AapcsEntry entryState (program.fnAddr "rlp_decode_append_u64") ∧
    program.CodeLoaded entryState.mem ∧
    (entryState.mem ⊨ DisproofRegion.listToSepProp regions) ∧
    entryState.mem.readBytes 0x30000 input.length = input.map UInt8.toBitVec ∧
    Steps program entryState finalState ∧ Returned entryState finalState ∧
    (finalState.readReg64 .x0 ≠ BitVec.ofNat 64 expectedCode ∨
     finalState.mem.readBytes 0x40000 40 ≠ expectedRecord.map UInt8.toBitVec) :=
  ⟨placement_valid, entry_valid, code_loaded, memory_valid, input_loaded.1,
   vecGrowthLoss_violates_spec⟩

end CaseStudies.AlloyRlp.Mutants.VecGrowthLoss
