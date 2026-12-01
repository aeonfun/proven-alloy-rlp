module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReturn
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaFullStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_meta_add_28_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 28#64) =
      some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 28, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000281#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- Only the registers saved on every metadata call. The slow path's
additional saves are not required by the free-list and bump fast paths. -/
def rawMetaFastSaved (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x19) ∗
    ((sp + 24#64) ↦₆₄ entry.readReg64 .x20)

/-- The real common fast tail clears both links and restores the caller.
All other bytes of the metadata slot remain in the separating frame. -/
theorem raw_meta_fast_return [RlpRawPlaced] (entry s0 : State)
    (slot prev next : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 632#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hslot : s0.readReg64 .x19 = slot)
    (hcs : Cs21Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (rawMetaFastSaved s0.sp entry ∗ (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (rawMetaFastSaved s0.sp entry ∗ (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64))) := by
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  rcases hcs with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv⟩
  unfold rawMetaFastSaved
  wp_stp64_cl m1 hm1 hcl hcl1
  iterate 4 wp_step
  have hrw := rwBytes_congr (fun a => congrFun hm1 a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hm1, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl1, h21, h22, h23, h24, h25, h26, h27, h28, hv]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hm1 a)
  · sep_frame

/-- The nonempty bump path executes its count test, cursor/count stores,
slot clearing and RET. No successful allocation or resource policy is
assumed: this branch makes no allocator or syscall call. -/
theorem raw_meta_bump_return [RlpRawPlaced] (entry s0 : State)
    (ctx slot count prev next : BitVec 64) (hnz : count ≠ 0#64)
    (hpc : s0.pc = rawPl25.base + 604#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = ctx)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs21Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 24#64) ↦₆₄ slot) ∗ ((ctx + 32#64) ↦₆₄ count)) ∗
        (rawMetaFastSaved s0.sp entry ∗ (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next)))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 24#64) ↦₆₄ (slot + 40#64)) ∗ ((ctx + 32#64) ↦₆₄ (count - 1#64)) ∗
          rawMetaFastSaved s0.sp entry ∗ (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64))) := by
  have hf620 := raw_meta_add_620_fetch rawPl25.base (fun _ => none)
  have hcount : (count == 0#64) = false := beq_false_of_ne hnz
  rcases hcs with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv⟩
  unfold rawMetaFastSaved
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  iterate 6 wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  have hperm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl2, h21, h22, h23, h24, h25, h26, h27, h28, hv]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_frame

/-- Pop the only free metadata node, clear the real context head and the
two node links, then return with the caller's complete ABI state restored. -/
theorem raw_meta_singleton_return [RlpRawPlaced] (entry s0 : State)
    (ctx slot : BitVec 64) (hne : slot ≠ 0#64)
    (hpc : s0.pc = rawPl25.base + 28#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs21Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((ctx + 16#64) ↦₆₄ slot) ∗ rawMetaFastSaved s0.sp entry ∗
        (slot ↦₆₄ slot) ∗ ((slot + 8#64) ↦₆₄ slot))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 16#64) ↦₆₄ 0#64) ∗ rawMetaFastSaved s0.sp entry ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64))) := by
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hslot : (slot == 0#64) = false := beq_false_of_ne hne
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  rcases hcs with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv⟩
  unfold rawMetaFastSaved
  iterate 6 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  have hperm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl2, h21, h22, h23, h24, h25, h26, h27, h28, hv]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_frame

/-- Pop the head of a nontrivial circular free list, repair both neighbor
links and update the head before clearing the returned node. The two
neighbors may coincide, as they do in a two-node list. -/
theorem raw_meta_linked_return [RlpRawPlaced] (entry s0 : State)
    (ctx slot prev next : BitVec 64) (hne : slot ≠ 0#64) (hnext : slot ≠ next)
    (hpc : s0.pc = rawPl25.base + 28#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs21Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((ctx + 16#64) ↦₆₄ slot) ∗ rawMetaFastSaved s0.sp entry ∗
        (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next) ∗
        ((prev + 8#64) ↦₆₄ slot) ∗ (next ↦₆₄ slot))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 16#64) ↦₆₄ next) ∗ rawMetaFastSaved s0.sp entry ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64) ∗
          ((prev + 8#64) ↦₆₄ next) ∗ (next ↦₆₄ prev))) := by
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hslot : (slot == 0#64) = false := beq_false_of_ne hne
  have hdiff : (slot == next) = false := beq_false_of_ne hnext
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  rcases hcs with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv⟩
  unfold rawMetaFastSaved
  iterate 7 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  iterate 4 wp_step
  have hperm := hm4.trans (hm3.trans (hm2.trans hm1))
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl4, h21, h22, h23, h24, h25, h26, h27, h28, hv]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_frame

end CaseStudies.AlloyRlp.Proofs.Raw
