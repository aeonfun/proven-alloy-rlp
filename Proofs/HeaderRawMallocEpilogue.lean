module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeUnlocked

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real common malloc epilogue restores all nine actually saved
register words and returns, retaining the unused eight stack bytes
and the allocation result in X0. The untouched high registers come from
actual preceding execution when this internal cut is composed. -/
theorem raw_malloc_epilogue [RlpRawPlaced] (entry s0 : State) (result : BitVec 64)
    (hpc : s0.pc = rawPl27.base + 1076#64) (hrun : s0.status = .Running)
    (hsp : s0.sp = entry.sp - 80#64) (hspA : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = result) (hcs : MallocImplUntouchedCS entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) s0
      (rawMallocSavedRegs s0.sp entry ∗ memRegion (s0.sp + 72#64) 8)
      (sepPost (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .x0 = result ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (memRegion (entry.sp - 80#64) 80)) := by
  unfold rawMallocSavedRegs
  rw [memRegion_eight]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim; intro unused
  iterate 6 wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simpa [arm64_norm] using hrun)
  constructor
  · rcases hcs with ⟨h26, h27, h28, hv⟩
    simp [arm64_norm, hx0, physPlusRw, CalleeSavedPreserved, MallocngProcPreserved,
      h26, h27, h28, hv, hcl]
  · rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
    cells_unfold
    apply Entails.sepExists_right (entry.readReg64 .fp)
    apply Entails.sepExists_right (entry.readReg64 .lr)
    apply Entails.sepExists_right (entry.readReg64 .x19)
    apply Entails.sepExists_right (entry.readReg64 .x20)
    apply Entails.sepExists_right (entry.readReg64 .x21)
    apply Entails.sepExists_right (entry.readReg64 .x22)
    apply Entails.sepExists_right (entry.readReg64 .x23)
    apply Entails.sepExists_right (entry.readReg64 .x24)
    apply Entails.sepExists_right (entry.readReg64 .x25)
    apply Entails.sepExists_right unused
    simp only [hsp, arm64_norm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
