module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocPotentialEnvInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Complete real malloc invoked from the actual decoder program, for
every supported request. The reviewed1024-byte stack is supplied intact;
the unused320 bytes and every accepted-brk token remain owned. No allocator
contract, count-invariant or successful-callee premise is assumed. -/
theorem raw_malloc_potential_decoder_call [RlpRawPlaced] (bud : MallocngBudget) (γ : GhostName)
    (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (s0 : State) (hpc : s0.pc = rawMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
        tp brkStart bud ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (sepPostState (RawMallocPotentialReturned bud.peakCount s0)
        (fun sf => rawMallocPotentialEnvStorage s0 sf bud γ tp brkStart req ivs ∗
          stackFrameAt (s0.sp - 704#64) 320))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝) := by
  have hc := raw_malloc_potential_env_call bud γ tp brkStart req ivs hmax
    (rawPC16.rebase rawPl16.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    s0 hpc hrun hsp hx0 hcl
  have hs : stackFrameAt s0.sp mallocngStackBytes =
      stackFrame s0 704 ∗ stackFrameAt (s0.sp - 704#64) 320 := by
    change stackFrameAt s0.sp (704 + 320) = _
    rw [stackFrameAt_split s0.sp 704 320, stackFrameAt_eq_memRegion _ 704 (by decide)]
  rw [hs, ← sepConj_assoc]
  exact raw_slot_frame_state hc

end CaseStudies.AlloyRlp.Proofs.Raw
