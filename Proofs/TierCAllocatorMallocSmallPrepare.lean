module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallCoarse

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The real original small-malloc entry, saved frame, complete size-class
selection and disabled-lock dispatch. All request values in this actual
branch are handled, and permissions/physical capacity are retained exactly.
The original frame is produced by execution, rather than supplied. -/
theorem tierCAllocatorVm_malloc_small_prepare [RlpTierCHeapPlaced]
    (s0 : State) (tp : BitVec 64) (req : Nat)
    (hreq : req ≤ 131051) (hx0 : (s0.readReg64 .x0).toNat = req)
    (hpc : s0.pc = tierCSmallEntryPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none))
      (tierCSmallPl27.base + 220#64) s0
      (stackFrame s0 704 ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = s0.sp - 80#64 ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧ MallocImplUntouchedCS s0 sf ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (sizeToClassUnits ((req + 3) / 16)) ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (sizeToClassUnits ((req + 3) / 16)) ∧
        sf.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock ∧
        (Q ⊢ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) := by
  have hmax : req ≤ MallocngMaxAllocSize := by rw [mallocngMaxAllocSize_eq]; omega
  have he := tierCAllocatorVm_malloc_small_entry s0 req hreq hmax hx0 hpc hrun hsp
  refine heapVecU8_seq_frame he
    (F := MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp) ?_
  intro sm Q hpcm hrunm ⟨hspm, hbrkm, hpermm, hphysm, hprocm, hcsm, h20m, hem⟩
  apply SepWP.weaken_pre (sepConj_mono_left hem)
  have h20 : sm.readReg64 .x20 = BitVec.ofNat 64 req := by rw [← h20m]; simp
  have hc := tierCAllocatorVm_malloc_sizeToClass (s0 := s0) (s := sm) (tp := tp)
    (F := MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624)
    hreq rfl hpcm hrunm hspm hprocm hcsm h20
  refine SepWP.weaken_pre (by sep_entail) (SepWP.mono hc ?_ (by wp_close_oom_default))
  intro sf Qf _ _ ⟨⟨hspf, hbrkf, hpermf, hphysf, hprocf, hcsf, h19f, h20f, h21f, h24f⟩, hef⟩
  exact ⟨hspf, hbrkf.trans hbrkm, hpermf.trans hpermm, hphysf.trans hphysm,
    hprocf, hcsf, h19f, h20f, h21f, h24f, Entails.trans hef (by sep_entail)⟩

end CaseStudies.AlloyRlp.Proofs
