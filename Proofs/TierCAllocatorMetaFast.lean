module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaFastMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaFast 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [0 → 88, 220 → 224, 604 → 648]

gen_placed_odd_sites tierCMetaFastPC25 tierCMetaFastLib25 tierCMetaFastTree25
  tierCMetaFast25_code_eq tierCMetaFast25_tree_size
  via_placement tierCMetaFastPl25 tierCMetaFastPlaceable25 [12 → 16]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaFast_context [RlpTierCHeapPlaced] :
    tierCMetaFastPl25.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaFastPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCMetaFastPC25_rebase_fetch_0x10 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaFastPC25.rebase b X).fetch (b + 16#64) =
      some (.addSubImm .W64 .ADD .x0 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000280#32) (r :=
    { off := 16, kind := .addLo12, sym := "__malloc_context" }) tierCMetaFastPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaFast25_code_eq tierCMetaFast25_tree_size tierCMetaFastPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaFast_context] using
      (blk_target_ext_zero (lib := tierCMetaFastLib25) (pl := tierCMetaFastPl25)
        (r := { off := 16, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaFastPC25_rebase_fetch_0x1c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaFastPC25.rebase b X).fetch (b + 28#64) =
      some (.addSubImm .W64 .ADD .x1 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000281#32) (r :=
    { off := 28, kind := .addLo12, sym := "__malloc_context" }) tierCMetaFastPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaFast25_code_eq tierCMetaFast25_tree_size tierCMetaFastPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaFast_context] using
      (blk_target_ext_zero (lib := tierCMetaFastLib25) (pl := tierCMetaFastPl25)
        (r := { off := 28, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaFastPC25_rebase_fetch_0x26c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaFastPC25.rebase b X).fetch (b + 620#64) =
      some (.addSubImm .W64 .ADD .x20 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000294#32) (r :=
    { off := 620, kind := .addLo12, sym := "__malloc_context" }) tierCMetaFastPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaFast25_code_eq tierCMetaFast25_tree_size tierCMetaFastPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaFast_context] using
      (blk_target_ext_zero (lib := tierCMetaFastLib25) (pl := tierCMetaFastPl25)
        (r := { off := 620, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

/-- Complete original metadata allocation from a singleton free list, including
entry, every list operation, zeroing, all saved registers, frame and RET.
No allocator or resource premise is used on this allocation-free path. -/
theorem tierCAllocatorVm_meta_fast_singleton [RlpTierCHeapPlaced] (s0 : State)
    (flag : BitVec 32) (slot link0 : BitVec 64)
    (hflag : flag ≠ 0#32) (hslot : slot ≠ 0#64)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
        ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ slot) ∗
        (slot ↦₆₄ link0) ∗ ((slot + 8#64) ↦₆₄ slot))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
          ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64))) := by
  wp_conv_pre => simp only [stackFrame, show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  wp_conv_pre => simp only [sepExists_sepConj_left, Nat.reduceMul, Nat.reduceSub]
  repeat' (apply SepWP.exists_elim; intro)
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 10 wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  wp_steps
  have _hp : m4.perm = s0.mem.perm := hm4.trans (hm3.trans (hm2.trans hm1))
  wp_done

/-- Complete non-singleton pop with arbitrary overwritten neighbor words.
The predecessor and successor may coincide, covering the two-node case with
exactly the same real writes. Only the two neighbor link words are changed. -/
theorem tierCAllocatorVm_meta_fast_nonsingleton_links [RlpTierCHeapPlaced] (s0 : State)
    (flag : BitVec 32) (slot prev next prevNext nextPrev : BitVec 64)
    (hflag : flag ≠ 0#32) (hslot : slot ≠ 0#64) (hnext : slot ≠ next)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
        ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ slot) ∗
        (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next) ∗
        ((prev + 8#64) ↦₆₄ prevNext) ∗ (next ↦₆₄ nextPrev))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
          ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ next) ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64) ∗
          ((prev + 8#64) ↦₆₄ next) ∗ (next ↦₆₄ prev))) := by
  wp_conv_pre => simp only [stackFrame, show (80 : Nat) = 8 * 10 by rfl,
    memRegion_cells _ 10 (by decide)]
  cells_unfold
  wp_conv_pre => simp only [sepExists_sepConj_left, Nat.reduceMul, Nat.reduceSub]
  repeat' (apply SepWP.exists_elim; intro)
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 11 wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step
  wp_str64_cl m4 hm4 hcl3 hcl4
  iterate 4 wp_step
  wp_str64_cl m5 hm5 hcl4 hcl5
  wp_step
  wp_stp64_cl m6 hm6 hcl5 hcl6
  wp_steps
  have _hp : m6.perm = s0.mem.perm :=
    hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  wp_done

/-- Complete non-singleton circular free-list pop from the original entry.
The predecessor and successor may coincide, covering the two-node case with
exactly the same real writes. Only the two neighbor link words are changed. -/
theorem tierCAllocatorVm_meta_fast_nonsingleton [RlpTierCHeapPlaced] (s0 : State)
    (flag : BitVec 32) (slot prev next : BitVec 64)
    (hflag : flag ≠ 0#32) (hslot : slot ≠ 0#64) (hnext : slot ≠ next)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
        ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ slot) ∗
        (slot ↦₆₄ prev) ∗ ((slot + 8#64) ↦₆₄ next) ∗
        ((prev + 8#64) ↦₆₄ slot) ∗ (next ↦₆₄ slot))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
          ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ next) ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64) ∗
          ((prev + 8#64) ↦₆₄ next) ∗ (next ↦₆₄ prev))) := by
  exact tierCAllocatorVm_meta_fast_nonsingleton_links s0 flag slot prev next slot slot
    hflag hslot hnext hpc hrun hsp hcl

/-- Complete original metadata allocation from the bump range, with an empty
free list. Exact capacity decrement and 40-byte slot advance are checked at
the real entry; the whole 80-byte ABI frame returns with unchanged VM fields. -/
theorem tierCAllocatorVm_meta_fast_bump [RlpTierCHeapPlaced] (s0 : State)
    (flag : BitVec 32) (slot count link0 link1 : BitVec 64)
    (hflag : flag ≠ 0#32) (hcount : count ≠ 0#64)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
        ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
        ((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ slot) ∗
        ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ count) ∗
        (slot ↦₆₄ link0) ∗ ((slot + 8#64) ↦₆₄ link1))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
          ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ (slot + 40#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ (count - 1#64)) ∗
          (slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64))) := by
  wp_conv_pre => simp only [stackFrame, show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  wp_conv_pre => simp only [sepExists_sepConj_left, Nat.reduceMul, Nat.reduceSub]
  repeat' (apply SepWP.exists_elim; intro)
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 13 wp_step
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_stp64_cl m4 hm4 hcl3 hcl4
  wp_steps
  have _hp : m4.perm = s0.mem.perm := hm4.trans (hm3.trans (hm2.trans hm1))
  wp_done

/-- Original initialized entry with both slot sources exhausted reaches the
real slow path. The exact saved frame is exposed for the subsequent VM calls;
all remaining stack bytes, context and process/VM state are preserved. -/
theorem tierCAllocatorVm_meta_empty_to_slow [RlpTierCHeapPlaced] (s0 : State)
    (flag : BitVec 32) (hflag : flag ≠ 0#32)
    (hpc : s0.pc = tierCMetaFastPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (tierCMetaFastPl25.base + 228#64) s0
      (stackFrame s0 80 ∗ ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
        ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
        ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x19 = 0#64 ∧
        sf.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
        sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧ sf.sp = s0.sp - 80#64 ∧
        CalleeSavedPreserved (((s0.writeReg64 .x19 0#64).writeReg64 .x20
          (Obj.pageOf (nestedMpl.ρ "__malloc_context"))).writeReg64 .fp (s0.sp - 80#64)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((s0.sp - 80#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 72#64) ↦₆₄ s0.readReg64 .lr) ∗
          ((s0.sp - 64#64) ↦₆₄ s0.readReg64 .x19) ∗
          ((s0.sp - 56#64) ↦₆₄ s0.readReg64 .x20) ∗ memRegion (s0.sp - 48#64) 48 ∗
          ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ flag) ∗
          ((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ 0#64))) := by
  wp_conv_pre => simp only [stackFrame, show (80 : Nat) = 8 * 10 by rfl,
    memRegion_cells _ 10 (by decide)]
  cells_unfold
  wp_conv_pre => simp only [sepExists_sepConj_left, Nat.reduceMul, Nat.reduceSub]
  repeat' (apply SepWP.exists_elim; intro)
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_steps
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_done

end CaseStudies.AlloyRlp.Proofs
