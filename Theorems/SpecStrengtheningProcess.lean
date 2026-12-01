module

public import CaseStudies.AlloyRlp.Spec.Contracts
public import CaseStudies.AlloyRlp.Spec.TierCContracts
public import VerifiedLibraries.Mallocng.Spec.Top
public import ProofLib.Abi.Aapcs

/-! The four shared non-heap postconditions only add process preservation.
These entailments reproduce their previous postconditions verbatim. All
preconditions and exceptional outcomes are unchanged. The derived record,
slice, scalar, bool, array, length and Tier C export contracts inherit the
corresponding entailment by unfolding their unchanged definitions. -/

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Non-heap preservation includes every field required by the heap contracts. -/
theorem NonHeapProcPreserved_strengthens {s0 sf : State}
    (h : NonHeapProcPreserved s0 sf) : MallocngProcPreserved s0 sf := by
  rcases h with ⟨hfs, ht, htp, hb, ho, hs, ha, _⟩
  exact ⟨hfs, ht, htp, hb, ho, hs, ha⟩

theorem headerDecodeSpec_strengthens (bytes : List UInt8) (buf out : BitVec 64) (s0 sf : State) :
    (headerDecodeSpec bytes).post (buf, out) s0 sf ⊢
      ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (outputFields bytes).2.2.2⌝ ∗
        inputBytes buf bytes ∗ expectedOutput out bytes :=
  sepConj_mono_left (Entails.pure_mono And.left)

theorem callSpec_strengthens (mpl : Obj.MultiPlacement)
    (args : CallMemory → List (Reg × BitVec 64)) (input initial : List UInt8)
    (result : Nat × List UInt8) (extra : Prop) (ia oa : Nat) (m : CallMemory) (s0 sf : State) :
    (callSpec mpl args input initial result extra ia oa).post m s0 sf ⊢
      ⌜sf.readReg64 .x0 = BitVec.ofNat 64 result.1⌝ ∗
        inputBytes m.input input ∗ pointsToBytes m.output (result.2.map UInt8.toBitVec) ∗
        memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗ alloyRlpMultiLib.dataInit mpl :=
  sepConj_mono_left (Entails.pure_mono And.left)

theorem tierCCallSpec_strengthens (mpl : Obj.MultiPlacement)
    (args : CallMemory → List (Reg × BitVec 64)) (input initial : List UInt8)
    (result : CallMemory → Nat × List UInt8) (extra : Prop) (ia oa : Nat)
    (m : CallMemory) (s0 sf : State) :
    (tierCCallSpec mpl args input initial result extra ia oa).post m s0 sf ⊢
      ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (result m).1⌝ ∗
        inputBytes m.input input ∗ pointsToBytes m.output ((result m).2.map UInt8.toBitVec) ∗
        memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗ alloyRlpTierCMultiLib.dataInit mpl :=
  sepConj_mono_left (Entails.pure_mono And.left)

theorem rlpNextSpec_strengthens (mpl : Obj.MultiPlacement) (payload initial : List UInt8)
    (m : CursorCallMemory) (s0 sf : State) :
    (rlpNextSpec mpl payload initial).post m s0 sf ⊢
      ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (rlpNextFields payload).2.2.2⌝ ∗
        inputBytes m.pointer payload ∗
        pointsToBytes m.cursor ((rlpCursorRecord (m.pointer.toNat + rlpNextAdvance payload)
          (rlpNextRemaining payload).length).map UInt8.toBitVec) ∗
        pointsToBytes m.output ((fourWords (rlpNextFields payload)).map UInt8.toBitVec) ∗
        memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗ alloyRlpTierCMultiLib.dataInit mpl :=
  sepConj_mono_left (Entails.pure_mono And.left)

end CaseStudies.AlloyRlp
