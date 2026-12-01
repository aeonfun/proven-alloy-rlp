module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveSaved
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkFinalize

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem raw_meta_brk_grow_accepted_store_saved [RlpRawPlaced] (s0 : State)
    (ctx priorCount priorBrk newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
    (hresult : s0.readReg64 .x22 = s0.readReg64 .x0)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 920#64) ↦₆₄ priorBrk))
      (sepPost (fun sf => sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ Cs25Preserved s0 sf)
        (((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ newBrk))) := by
  have hf508 := raw_meta_add_508_fetch rawPl25.base (fun _ => none)
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 = 0#64 := by rw [hresult]; bv_arith
  iterate 4 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  have hperm : m2.perm = s0.mem.perm := hm2.trans hm1
  have hphysical : rwBytes m2 = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hpage, hnew, hperm, physPlusRw, hphysical, MallocngProcPreserved, Cs25Preserved, hcl2]
  · sep_frame


theorem raw_meta_brk_fallback_empty_saved [RlpRawPlaced] (s0 : State)
    (ctx prior : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 304#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 332#64) s0
      (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior))
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x23 = ctx ∧
        sf.readReg64 .x22 = 2#64 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ Cs25Preserved s0 sf)
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))) := by
  have hf304 := raw_meta_add_304_fetch rawPl25.base (fun _ => none)
  have hf324 := raw_meta_add_324_fetch rawPl25.base (fun _ => none)
  wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step; wp_step; wp_step
  have hphysical : rwBytes m1 = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hm1 a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hm1, physPlusRw, hphysical, MallocngProcPreserved, Cs25Preserved, hcl1]
  · sep_frame


theorem raw_meta_brk_grow_rejected_saved [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 ≠ s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 304#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf ∧ Cs25Preserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 ≠ 0#64 := by
    intro hz
    apply he
    bv_arith
  unfold MallocngProcPreserved Cs25Preserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm, he]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
