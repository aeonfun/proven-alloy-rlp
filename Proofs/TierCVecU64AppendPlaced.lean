module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AllocatorGrowAll
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Inline

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 0 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 203 rebase rho sub [0 → 808]

def tierCU64AppendLocals (sp vec cursor data : BitVec 64) (capacity length remaining : Nat) : SepProp :=
  ((sp + 8#64) ↦₆₄ cursor) ∗ ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
    (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
    ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length)

/-- Loop state preserved by both inline insertion and real growth. The Rust
result pointer and RawVec pointer return in x0/x2; the outer header cursor is
already committed and x1 is no longer live. Saved caller registers remain in
the actual frame for the final ABI return. -/
def tierCU64AppendStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem tierCU64AppendStable_trans {s0 sm sf : State}
    (hm : tierCU64AppendStable s0 sm) (hf : tierCU64AppendStable sm sf) :
    tierCU64AppendStable s0 sf := by
  unfold tierCU64AppendStable MallocngProcPreserved at *
  simp_all

end CaseStudies.AlloyRlp.Proofs
