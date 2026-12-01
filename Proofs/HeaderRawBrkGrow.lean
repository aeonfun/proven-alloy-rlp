module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkStep
public import CaseStudies.AlloyRlp.Proofs.HeaderRawVmPhysical
public import VerifiedLibraries.Mallocng.Proofs.AllocMetaHelpers

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual metadata brk-growth request and standard SVC, with both
successful growth and collision rejection. It returns fresh zero bytes on
growth, cannot promote any old mapped byte, and conserves physical
potential exactly. Terminal OOM retains exact unchanged memory and physical budget. -/
theorem raw_meta_brk_grow_complete [RlpRawPlaced] (s0 : State) (newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 284#64) (hrun : s0.status = .Running)
    (hnew : s0.readReg64 .x22 = newBrk) (hne : newBrk ≠ 0#64)
    (hmin : s0.brkStart.toNat ≤ newBrk.toNat) (hlt : s0.brk.toNat < newBrk.toNat)
    (hold : 4096 ∣ s0.brk.toNat) (halign : 4096 ∣ newBrk.toNat) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 296#64) s0 emp
      (fun sf Q => sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧ physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        ((sf.readReg64 .x0 = newBrk ∧ sf.brk = newBrk ∧
          sf.mem = s0.mem.mapZero s0.brk (newBrk.toNat - s0.brk.toNat) ∧
          newBrk.toNat ≤ 2^48 ∧
          s0.mem.canMap s0.brk (newBrk.toNat - s0.brk.toNat) = true ∧
          (Q ⊢ (s0.brk ↦ₛ List.replicate (newBrk.toNat - s0.brk.toNat) 0#8) ∗
            memMapped s0.brk (newBrk.toNat - s0.brk.toNat))) ∨
         (sf.readReg64 .x0 = s0.brk ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
          (Q ⊢ emp))))
      (fun sf => ⌜sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧
        s0.physMemAvail < newBrk.toNat - s0.brk.toNat⌝) := by
  wp_step; wp_step
  refine raw_step_svc_brk_grow (newBrk := newBrk)
    (by wp_norm_lhs) (by simp [arm64_norm, hrun]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) hne (by simpa [arm64_norm] using hmin)
    (by simpa [arm64_norm] using hlt) (by simpa [arm64_norm] using hold)
    halign ?_ ?_ ?_ ?_
  · change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_brk _ (by simp [arm64_norm])
  · intro m' hfit hphys hcan hm' _
    simp only [arm64_norm] at hcan hm'
    subst m'
    have hb := raw_vm_map_balance (by omega : s0.brk.toNat +
      (newBrk.toNat - s0.brk.toNat) ≤ 2^64) hcan
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨by simp [arm64_norm], ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · simp [MallocngProcPreserved, arm64_norm]
    · simp [CalleeSavedPreserved, arm64_norm]
    · simp only [physPlusRw, arm64_norm, hb]
      simp only [arm64_norm] at hphys
      omega
    · exact heapRwUpgrade_mapZero _ _ _ []
    · refine ⟨by simp [arm64_norm], rfl, rfl, hfit, ?_, ?_⟩
      · simpa only [arm64_norm] using hcan
      · simpa only [arm64_norm, sepConj_emp] using
        (Entails.refl ((s0.brk ↦ₛ List.replicate (newBrk.toNat - s0.brk.toNat) 0#8) ∗
          memMapped s0.brk (newBrk.toNat - s0.brk.toNat)))
  · apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    exact ⟨by simp [arm64_norm], by simp [MallocngProcPreserved, arm64_norm],
      by simp [CalleeSavedPreserved, arm64_norm],
      rfl, heapRwUpgrade_of_perm _ _ [] (fun _ => rfl),
      Or.inr ⟨by simp [arm64_norm], rfl, rfl, Entails.refl _⟩⟩
  · intro hshort R hmR
    exact Satisfies.pure_intro ⟨rfl, rfl, rfl, by simpa [arm64_norm] using hshort⟩
      (Satisfies.drop_left hmR)

end CaseStudies.AlloyRlp.Proofs.Raw
