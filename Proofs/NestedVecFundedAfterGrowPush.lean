module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedPendingPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual growth return backedge and complete pending descriptor store,
with all initialized prefix/spare bytes and the real heap post preserved. -/
theorem nestedVec_after_grow_push_tight [RlpTierCHeapPlaced] (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (s0 : State)
    (values : List UInt8) (a : TierCAllocation) (p data tp brkStart : BitVec 64)
    (capacity used remaining : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hlen : bs.length = 24 * used)
    (hwf : (MallocngTightInitBlock γ 16).pureWf data (24 * capacity, bs))
    (hroom : used < capacity) (hcap : 24 * capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 448#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 used)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p data capacity used remaining ∗
        (MallocngTightInitBlock γ 16).interp data (24 * capacity, bs) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (used + 1) ∧
        nestedVecPushStable s0 sf ∧ ProofLib.NonSyscallPreserved s0 sf ∧
        (MallocngTightInitBlock γ 16).pureWf data
          (24 * capacity, bs ++ nestedDecodedRustBytes [(values, a)]) ∧
        (Q ⊢ nestedVecLoopLocals s0.sp p data capacity (used + 1) remaining ∗
          (MallocngTightInitBlock γ 16).interp data
            (24 * capacity, bs ++ nestedDecodedRustBytes [(values, a)]) ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  have hp := nestedVec_pending_push_tight γ A (s0.setPC (nestedPl13.base + 364#64))
    values a p data tp brkStart capacity used remaining bs b ivs hlen hwf hroom hcap hb
    rfl (by simpa using hrun) (by simpa [State.spAligned] using hsp)
    (by simpa using hx20) (by simpa using hx23) (by simpa using hx24)
    (by simpa using hx25) (by simpa using hx26)
  wp_step
  simpa [MallocngPostEnv, MallocngEnv, nestedVecPushStable, MallocngProcPreserved, ProofLib.NonSyscallPreserved] using hp

end CaseStudies.AlloyRlp.Proofs
