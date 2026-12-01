module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaCommit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def rawMetaSavedRegs (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x19) ∗ ((sp + 24#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 32#64) ↦₆₄ entry.readReg64 .x21) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .x23) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .x24)

@[simp, arm64_norm] theorem raw_meta_add_620_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 620#64) =
      some (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 620, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000294#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- The actual metadata success tail updates the bump cursor/count,
clears the reserved slot, restores every saved register, and executes RET.
Permissions and physical potential are unchanged by the entire tail. -/
theorem raw_meta_finish [RlpRawPlaced] (entry s0 : State)
    (ctx ap priorAvail priorCount : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 740#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hx1 : s0.readReg64 .x1 = ctx) (hx0 : s0.readReg64 .x0 = 100#64)
    (hcs : s0.readReg64 .x25 = entry.readReg64 .x25 ∧
      s0.readReg64 .x26 = entry.readReg64 .x26 ∧
      s0.readReg64 .x27 = entry.readReg64 .x27 ∧
      s0.readReg64 .x28 = entry.readReg64 .x28 ∧
      calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
        ((ctx + 32#64) ↦₆₄ priorCount) ∗ ((ctx + 64#64) ↦₆₄ ap) ∗
        ((ap + 24#64) ↦₆₄ 0#64) ∗ ((ap + 32#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ (ap + 64#64)) ∗
          ((ctx + 32#64) ↦₆₄ 100#64) ∗ ((ctx + 64#64) ↦₆₄ ap) ∗
          ((ap + 24#64) ↦₆₄ 0#64) ∗ ((ap + 32#64) ↦₆₄ 0#64))) := by
  have hf620 := raw_meta_add_620_fetch rawPl25.base (fun _ => none)
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  rcases hcs with ⟨h25, h26, h27, h28, hv⟩
  unfold rawMetaSavedRegs
  iterate 7 wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  have hperm : m2.perm = s0.mem.perm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl2, h25, h26, h27, h28, hv]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_frame

end CaseStudies.AlloyRlp.Proofs.Raw
