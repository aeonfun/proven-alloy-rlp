module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaFast
public import ProofLib.GenPlacedOddSites

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_placed_odd_sites rawPC25 rawLib25 rawTree25 raw25_code_eq raw25_tree_size
  via_placement rawPl25 rawPlaceable25 [12 → 16]

@[simp, arm64_norm] theorem raw_meta_add_16_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 16#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 16, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000280#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- Actual metadata prologue and initialized-context branch. All caller
registers needed by either fast return are retained, and only the 32 bytes
really saved by this path are assigned values in the returned stack frame. -/
theorem raw_meta_initialized_entry [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ stackFrame s0 80)
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .x20 + lo12Of ctx = ctx ∧ Cs21Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 8#64) ↦₃₂ 1#32) ∗ rawMetaFastSaved (s0.sp - 80#64) s0 ∗
          memRegion (s0.sp - 48#64) 48)) := by
  dsimp only
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hf16 := raw_meta_add_16_fetch rawPl25.base (fun _ => none)
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v80
  apply SepWP.exists_elim; intro v72
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v24
  apply SepWP.exists_elim; intro v16
  apply SepWP.exists_elim; intro v8
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  have hperm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      Cs21Preserved, hcl2]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · unfold rawMetaFastSaved
    rw [show (48 : Nat) = 8 * 6 by rfl, memRegion_cells _ 6 (by decide)]
    cells_unfold
    try simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Entails.sepExists_right v48 ?_
    refine Entails.sepExists_right v40 ?_
    refine Entails.sepExists_right v32 ?_
    refine Entails.sepExists_right v24 ?_
    refine Entails.sepExists_right v16 ?_
    refine Entails.sepExists_right v8 ?_
    sep_entail

/-- Complete initialized bump allocation from the actual function entry,
including every save and restore. The untouched 48 stack bytes need no
invented saved-register values. This is a local allocator branch proof;
its context/slot ownership will be obtained from the inflight invariant. -/
theorem raw_meta_initialized_bump [RlpRawPlaced] (s0 : State)
    (slot count prev next : BitVec 64) (hnz : count ≠ 0#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
        ((ctx + 24#64) ↦₆₄ slot) ∗ ((ctx + 32#64) ↦₆₄ count) ∗
        (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next) ∗ stackFrame s0 80)
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
          ((ctx + 24#64) ↦₆₄ (slot + 40#64)) ∗ ((ctx + 32#64) ↦₆₄ (count - 1#64)) ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64) ∗ stackFrame s0 80)) := by
  dsimp only
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hf16 := raw_meta_add_16_fetch rawPl25.base (fun _ => none)
  have hf620 := raw_meta_add_620_fetch rawPl25.base (fun _ => none)
  have hcount : (count == 0#64) = false := beq_false_of_ne hnz
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v80
  apply SepWP.exists_elim; intro v72
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v24
  apply SepWP.exists_elim; intro v16
  apply SepWP.exists_elim; intro v8
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 13 wp_step
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_stp64_cl m4 hm4 hcl3 hcl4
  iterate 4 wp_step
  have hperm := hm4.trans (hm3.trans (hm2.trans hm1))
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl4]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · refine Entails.sepExists_right (s0.readReg64 .fp) ?_
    refine Entails.sepExists_right (s0.readReg64 .lr) ?_
    refine Entails.sepExists_right (s0.readReg64 .x19) ?_
    refine Entails.sepExists_right (s0.readReg64 .x20) ?_
    refine Entails.sepExists_right v48 ?_
    refine Entails.sepExists_right v40 ?_
    refine Entails.sepExists_right v32 ?_
    refine Entails.sepExists_right v24 ?_
    refine Entails.sepExists_right v16 ?_
    refine Entails.sepExists_right v8 ?_
    sep_entail

/-- Complete initialized singleton free-list path from the actual entry through RET. -/
theorem raw_meta_initialized_singleton [RlpRawPlaced] (s0 : State)
    (slot : BitVec 64) (hne : slot ≠ 0#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ slot) ∗ stackFrame s0 80 ∗
        (slot ↦₆₄ slot) ∗ ((slot + 8#64) ↦₆₄ slot))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗ stackFrame s0 80 ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64))) := by
  dsimp only
  have hf16 := raw_meta_add_16_fetch rawPl25.base (fun _ => none)
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hslot : (slot == 0#64) = false := beq_false_of_ne hne
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v80
  apply SepWP.exists_elim; intro v72
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v24
  apply SepWP.exists_elim; intro v16
  apply SepWP.exists_elim; intro v8
  wp_stp64_cl me1 hme1 hcl hcle1
  wp_step
  wp_stp64_cl me2 hme2 hcle1 hcle2
  iterate 4 wp_step
  iterate 6 wp_step
  wp_str64_cl m1 hm1 hcle2 hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  have hperm := hm2.trans (hm1.trans (hme2.trans hme1))
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl2]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · refine Entails.sepExists_right (s0.readReg64 .fp) ?_
    refine Entails.sepExists_right (s0.readReg64 .lr) ?_
    refine Entails.sepExists_right (s0.readReg64 .x19) ?_
    refine Entails.sepExists_right (s0.readReg64 .x20) ?_
    refine Entails.sepExists_right v48 ?_
    refine Entails.sepExists_right v40 ?_
    refine Entails.sepExists_right v32 ?_
    refine Entails.sepExists_right v24 ?_
    refine Entails.sepExists_right v16 ?_
    refine Entails.sepExists_right v8 ?_
    sep_entail

/-- Complete initialized linked free-list path from the actual entry through RET. -/
theorem raw_meta_initialized_linked [RlpRawPlaced] (s0 : State)
    (slot prev next : BitVec 64) (hne : slot ≠ 0#64) (hnext : slot ≠ next)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ slot) ∗ stackFrame s0 80 ∗
        (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next) ∗
        ((prev + 8#64) ↦₆₄ slot) ∗ (next ↦₆₄ slot))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ next) ∗ stackFrame s0 80 ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64) ∗
          ((prev + 8#64) ↦₆₄ next) ∗ (next ↦₆₄ prev))) := by
  dsimp only
  have hf16 := raw_meta_add_16_fetch rawPl25.base (fun _ => none)
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hslot : (slot == 0#64) = false := beq_false_of_ne hne
  have hdiff : (slot == next) = false := beq_false_of_ne hnext
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  try simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v80
  apply SepWP.exists_elim; intro v72
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v24
  apply SepWP.exists_elim; intro v16
  apply SepWP.exists_elim; intro v8
  wp_stp64_cl me1 hme1 hcl hcle1
  wp_step
  wp_stp64_cl me2 hme2 hcle1 hcle2
  iterate 4 wp_step
  iterate 7 wp_step
  wp_str64_cl m1 hm1 hcle2 hcl1
  wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  iterate 4 wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  iterate 4 wp_step
  have hperm := hm4.trans (hm3.trans (hm2.trans (hm1.trans (hme2.trans hme1))))
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      CalleeSavedPreserved, hcl4]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · refine Entails.sepExists_right (s0.readReg64 .fp) ?_
    refine Entails.sepExists_right (s0.readReg64 .lr) ?_
    refine Entails.sepExists_right (s0.readReg64 .x19) ?_
    refine Entails.sepExists_right (s0.readReg64 .x20) ?_
    refine Entails.sepExists_right v48 ?_
    refine Entails.sepExists_right v40 ?_
    refine Entails.sepExists_right v32 ?_
    refine Entails.sepExists_right v24 ?_
    refine Entails.sepExists_right v16 ?_
    refine Entails.sepExists_right v8 ?_
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
