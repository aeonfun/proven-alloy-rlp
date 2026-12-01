module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyState

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Common slow prologue after lazy init (or the initialized entry branch).
The actual empty free/bump tests, four saves and libc page-size maximum
establish every register needed by the subsequent metadata dispatcher. -/
theorem raw_meta_after_init_slow [RlpRawPlaced] (s0 : State)
    (ctx pages : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 28#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 260#64) s0
      (((ctx + 16#64) ↦₆₄ 0#64) ∗ ((ctx + 32#64) ↦₆₄ 0#64) ∗
        ((ctx + 40#64) ↦₆₄ pages) ∗
        ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ memRegion (s0.sp + 32#64) 32)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x1 = ctx ∧
        sf.readReg64 .x2 = pages ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x24 = 4096#64 ∧ Cs25Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 16#64) ↦₆₄ 0#64) ∗ ((ctx + 32#64) ↦₆₄ 0#64) ∗
          ((ctx + 40#64) ↦₆₄ pages) ∗
          ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 48#64) ↦₆₄ s0.readReg64 .x23) ∗
          ((s0.sp + 56#64) ↦₆₄ s0.readReg64 .x24))) := by
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hf244 := raw_meta_libc_244_fetch rawPl25.base (fun _ => none)
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  rw [show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)]
  simp only [cells_succ, cells_zero, sepConj_emp, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v56
  iterate 6 wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  have hperm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      Cs25Preserved, hcl2]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
