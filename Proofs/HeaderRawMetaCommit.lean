module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkInitialAllocate
public import VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_meta_add_672_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 672#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 672, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000280#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_meta_add_708_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 708#64) =
      some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 708, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000281#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_meta_secret_716_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 716#64) =
      some (.ldr .W64 .X64 false (.gpr 2#5)
        (.Offset (.gpr 20#5) (lo12Of (rawPl25.ρ "__malloc_context")))) := by
  exact PlacedLib.fetch_rebase_ldstLo12_of_placeable
    (r := {off := 716, kind := .ldst64Lo12, sym := "__malloc_context"})
    (w := 0xf9400282#32) (scale := 3) rawPlaceable25 (by rfl_kernel) rfl
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl rfl rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl

/-- Commit an activated metadata page to the real allocator list. Both
empty-list and nonempty-list branches are executed; context/page ownership
is retained and every store preserves permissions and physical potential. -/
theorem raw_meta_commit [RlpRawPlaced] (s0 : State)
    (ctx ap secret count head tail priorArea priorNext : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 672#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hap : s0.readReg64 .x21 = ap)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 740#64) s0
      ((ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ count) ∗
        ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
        ((ctx + 72#64) ↦₆₄ priorArea) ∗ (ap ↦₆₄ 0#64) ∗
        ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 0#32) ∗
        (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        sf.readReg64 .x0 = 100#64 ∧ sf.readReg64 .x1 = ctx ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        ((ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ (count - 1#64)) ∗
          ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
          ((ctx + 64#64) ↦₆₄ ap) ∗ ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗
          (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗
          ((ap + 16#64) ↦₃₂ 101#32) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap))) := by
  have hf672 := raw_meta_add_672_fetch rawPl25.base (fun _ => none)
  have hf708 := raw_meta_add_708_fetch rawPl25.base (fun _ => none)
  have hf716 := raw_meta_secret_716_fetch rawPl25.base (fun _ => none)
  by_cases ht : tail = 0#64
  · subst tail
    simp only [ite_true, sepConj_emp]
    wp_step; wp_step; wp_step
    wp_str64_cl m1 hm1 hcl hcl1
    wp_step; wp_step
    wp_str64_cl m2 hm2 hcl1 hcl2
    wp_step
    wp_str64_cl m3 hm3 hcl2 hcl3
    iterate 5 wp_step
    wp_str64_cl m4 hm4 hcl3 hcl4
    wp_str64_cl m5 hm5 hcl4 hcl5
    wp_step
    wp_str32_cl m6 hm6 hcl5 hcl6
    have hperm : m6.perm = s0.mem.perm := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hrw := rwBytes_congr (fun a => congrFun hperm a)
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    constructor
    · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
        CalleeSavedPreserved, hcl6]
      exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
    · sep_frame
  · simp only [ite_eq_right ht]
    have htail : (tail == 0#64) = false := beq_false_of_ne ht
    wp_step; wp_step; wp_step
    wp_str64_cl m1 hm1 hcl hcl1
    wp_step; wp_step
    wp_str64_cl m2 hm2 hcl1 hcl2
    wp_step
    wp_str64_cl m3 hm3 hcl2 hcl3
    iterate 4 wp_step
    wp_str64_cl m4 hm4 hcl3 hcl4
    wp_str64_cl m5 hm5 hcl4 hcl5
    wp_step
    wp_str32_cl m6 hm6 hcl5 hcl6
    have hperm : m6.perm = s0.mem.perm := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hrw := rwBytes_congr (fun a => congrFun hperm a)
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    constructor
    · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
        CalleeSavedPreserved, hcl6]
      exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
    · sep_frame

end CaseStudies.AlloyRlp.Proofs.Raw
