module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAuxvScan

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem raw_meta_libc_pair [RlpRawPlaced] {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = rawPl25.base + 108#64) (hrun : s.status = .Running)
    (hnext : SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) tgt
      ((s.writeReg64 (.gpr 0#5) (rawPl25.ρ "__libc")).setPC
        (rawPl25.base + 116#64)) P post oom) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) tgt s P post oom := by
  let r : RelocEntry := {off := 108, kind := .adrpHi21, sym := "__libc"}
  have ht : rawLib25.text.target rawPl25 r = rawPl25.ρ "__libc" :=
    blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__libc") rfl (by rfl_kernel) rfl
  refine CodeBlock.sepWP_relaxablePair rawPlaceable25.text rfl rfl
    (by decide) (show rawLib25.text.relocAt? 108 = some r by decide)
    (show (rawLib25.text.wordAt 108).extractLsb' 0 5 = 0#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := rawPl25.base)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := rawPl25.base)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide)
  · simpa only [ht] using hnext

@[simp, arm64_norm] theorem raw_meta_add_192_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 192#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 192, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000280#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_meta_secret_204_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 204#64) =
      some (.str .X64 (.gpr 2#5)
        (.Offset (.gpr 20#5) (lo12Of (rawPl25.ρ "__malloc_context")))) := by
  exact PlacedLib.fetch_rebase_ldstLo12_of_placeable
    (r := {off := 204, kind := .ldst64Lo12, sym := "__malloc_context"})
    (w := 0xf9000282#32) (scale := 3) rawPlaceable25 (by rfl_kernel) rfl
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl rfl rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl

/-- The real uninitialized entry branch reaches lazy initialization with
its actual 32 bytes of saved registers. There is no incoming argument,
flag, frame-pointer or syscall-number premise. -/
theorem raw_meta_lazy_entry [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 92#64) s0
      (((ctx + 8#64) ↦₃₂ 0#32) ∗ stackFrame s0 80)
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .fp = s0.sp - 80#64 ∧
        sf.readReg64 .x20 + lo12Of ctx = ctx ∧ Cs21Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 8#64) ↦₃₂ 0#32) ∗ rawMetaFastSaved (s0.sp - 80#64) s0 ∗
          memRegion (s0.sp - 48#64) 48)) := by
  dsimp only
  have hf16 := raw_meta_add_16_fetch rawPl25.base (fun _ => none)
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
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
    refine Entails.sepExists_right v48 ?_
    refine Entails.sepExists_right v40 ?_
    refine Entails.sepExists_right v32 ?_
    refine Entails.sepExists_right v24 ?_
    refine Entails.sepExists_right v16 ?_
    refine Entails.sepExists_right v8 ?_
    sep_entail

/-- Actual lazy-initialization request prefix, including both linker
encodings of the libc address pair. The initial stack-derived secret is
only a temporary; the AT_RANDOM copy overwrites it later. -/
theorem raw_meta_lazy_prefix [RlpRawPlaced] (s0 : State) (auxv old : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 172#64) s0
      (memRegion (s0.sp + 32#64) 16 ∗ ((s0.sp + 72#64) ↦₆₄ old) ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ auxv))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.sp ∧
        sf.readReg64 .x0 = auxv ∧ sf.readReg64 .x19 = 0#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.sp + 72#64 ∧
        sf.readReg64 .x22 = rawPl25.ρ "__libc" ∧ Cs23Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 72#64) ↦₆₄ ((s0.sp + 72#64) * 1103515245#64)) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ auxv))) := by
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  rw [show (16 : Nat) = 8 * 2 by rfl, memRegion_cells _ 2 (by decide)]
  simp only [cells_succ, cells_zero, sepConj_emp, sepExists_sepConj_left,
    sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v40
  wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  iterate 2 wp_step
  refine raw_meta_libc_pair (by simp [arm64_norm]) (by simp [arm64_norm, hrun]) ?_
  iterate 3 wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  iterate 2 wp_step
  have hperm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hfp, hperm, hrw, physPlusRw, MallocngProcPreserved,
      Cs23Preserved, Cs25Preserved, hcl2]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_entail

/-- A real zero auxiliary tag commits the copied secret, sets initDone,
restores the two lazy-path registers, and branches to the common metadata
dispatch. The source auxiliary word remains owned and unchanged. -/
theorem raw_meta_lazy_finish [RlpRawPlaced] (s0 : State)
    (ptr ctx sec oldSecret : BitVec 64) (oldFlag : BitVec 32)
    (idx : Nat) (saved21 saved22 : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 172#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = ptr)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (16 * idx))
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 0#64) ∗
        (ctx ↦₆₄ oldSecret) ∗ ((ctx + 8#64) ↦₃₂ oldFlag) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 72#64) ↦₆₄ sec))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (16 * idx) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = saved21 ∧ sf.readReg64 .x22 = saved22 ∧
        Cs23Preserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 0#64) ∗
          (ctx ↦₆₄ sec) ∗ ((ctx + 8#64) ↦₃₂ 1#32) ∗
          ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
          ((s0.sp + 72#64) ↦₆₄ sec))) := by
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  have hf192 := raw_meta_add_192_fetch rawPl25.base (fun _ => none)
  have hf204 := raw_meta_secret_204_fetch rawPl25.base (fun _ => none)
  iterate 6 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str32_cl m2 hm2 hcl1 hcl2
  iterate 2 wp_step
  have hperm := hm2.trans hm1
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hx19, hperm, hrw, physPlusRw, MallocngProcPreserved,
      Cs23Preserved, Cs25Preserved, hcl2]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
