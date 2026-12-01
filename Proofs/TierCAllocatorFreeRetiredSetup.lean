module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeKeptReturn
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRetiredReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem free_calleeSaved22_of_preserved {s0 sf : State} (h : CalleeSavedPreserved s0 sf) :
    CalleeSaved22_28 s0 sf :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The original caller saves both retirement results and executes stock
unlock. No assumption about the returned retirement length is needed. -/
theorem free_unlock_enter [RlpTierCHeapPlaced]
    (s : State) (addr len : BitVec 64)
    (hpc : s.pc = tierCFreePl24.base + 708#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (h0 : s.readReg64 .x0 = addr) (h1 : s.readReg64 .x1 = len)
    (h21 : s.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 724#64) s (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32)
      (sepPost (fun sf => sf.sp = s.sp ∧
        CalleeSavedPreserved ((s.writeReg64 .x19 len).writeReg64 .x20 addr) sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧ sf.mem = s.mem ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.readReg64 .x19 = len ∧ sf.readReg64 .x20 = addr)
        (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32)) := by
  simp only [Reg.x0, Reg.x1, Reg.x21] at h0 h1 h21
  wp_steps 3
  refine SepWP.mono (free_unlock_call _ tierCEnframeStoreAddrs.lock
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hal)
    (by simp [arm64_norm]) hcl) ?_
  rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hbrkf, hmemf, hphysf, hQ⟩
  refine ⟨?_, hQ⟩
  simp only [arm64_norm] at hspf hcsf hprocf hbrkf hmemf hphysf
  exact ⟨hspf, by simpa only [CalleeSavedPreserved, arm64_norm] using hcsf,
    hprocf, hbrkf, hmemf, hphysf,
    by simpa only [arm64_norm] using hcsf.1,
    by simpa only [arm64_norm] using hcsf.2.1⟩

@[simp, arm64_norm, wp_norm] theorem free_errno_target [RlpTierCHeapPlaced] :
    tierCFreePl24.base + 728#64 +
      (tierCFreePl24.ρ "__errno_location" - tierCFreePl24.base - 728#64) = tierCVmPl20.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpTierCHeapMultiLib.blocks = some (20, 0) := by decide
  have he : tierCFreePl24.ρ "__errno_location" = tierCVmPl20.base := by
    simp [tierCFreePl24, tierCVmPl20, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_arith

/-- Real nonzero retirement branch, TLS errno lookup, errno load and exact
munmap arguments. All memory, physical reserve and unsaved ABI registers
are preserved by these original instructions and the actual TLS leaf. -/
theorem free_retired_setup [RlpTierCHeapPlaced]
    (s : State) (addr len : BitVec 64) (errno : BitVec 32)
    (hlen : len ≠ 0#64)
    (hpc : s.pc = tierCFreePl24.base + 724#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true)
    (h19 : s.readReg64 .x19 = len) (h20 : s.readReg64 .x20 = addr)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 748#64) s ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno)
      (sepPost (fun sf => sf.sp = s.sp ∧ CalleeSaved22_28 s sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧ sf.mem = s.mem ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.readReg64 .x0 = addr ∧
        sf.readReg64 .x1 = len ∧ sf.readReg32 .x19 = errno ∧
        sf.readReg64 .x21 = s.tpidrEl0 - 0xa4#64)
        ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) := by
  simp only [Reg.x19, Reg.x20] at h19 h20
  wp_step
  wp_step
  wp_call_block tierCAllocatorVm_errno_ok ()
  simp only [MallocngProcPreserved] at *
  wp_steps 4
  wp_done

end CaseStudies.AlloyRlp.Proofs.TierCFree
