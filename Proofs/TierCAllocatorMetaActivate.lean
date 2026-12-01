module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserve

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaActMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaAct 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [596 → 600, 604 → 648, 672 → 756]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaAct_context [RlpTierCHeapPlaced] :
    tierCMetaActPl25.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaActPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCMetaActPC25_rebase_fetch_0x26c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaActPC25.rebase b X).fetch (b + 620#64) =
      some (.addSubImm .W64 .ADD .x20 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000294#32) (r :=
    { off := 620, kind := .addLo12, sym := "__malloc_context" }) tierCMetaActPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaAct25_code_eq tierCMetaAct25_tree_size tierCMetaActPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaAct_context] using
      (blk_target_ext_zero (lib := tierCMetaActLib25) (pl := tierCMetaActPl25)
        (r := { off := 620, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaActPC25_rebase_fetch_0x2a0 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaActPC25.rebase b X).fetch (b + 672#64) =
      some (.addSubImm .W64 .ADD .x0 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000280#32) (r :=
    { off := 672, kind := .addLo12, sym := "__malloc_context" }) tierCMetaActPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaAct25_code_eq tierCMetaAct25_tree_size tierCMetaActPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaAct_context] using
      (blk_target_ext_zero (lib := tierCMetaActLib25) (pl := tierCMetaActPl25)
        (r := { off := 672, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaActPC25_rebase_fetch_0x2c4 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaActPC25.rebase b X).fetch (b + 708#64) =
      some (.addSubImm .W64 .ADD .x1 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000281#32) (r :=
    { off := 708, kind := .addLo12, sym := "__malloc_context" }) tierCMetaActPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaAct25_code_eq tierCMetaAct25_tree_size tierCMetaActPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaAct_context] using
      (blk_target_ext_zero (lib := tierCMetaActLib25) (pl := tierCMetaActPl25)
        (r := { off := 708, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaActPC25_rebase_fetch_0x2cc [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaActPC25.rebase b X).fetch (b + 716#64) =
      some (.ldr .W64 .X64 false .x2 (.Offset .x20 (lo12Of (nestedMpl.ρ "__malloc_context")))) := by
  exact PlacedLib.fetch_rebase_ldstLo12_of_placeable (w := 0xf9400282#32)
    (r := { off := 716, kind := .ldst64Lo12, sym := "__malloc_context" }) (scale := 3)
    tierCMetaActPlaceable25 (by rfl_kernel) rfl
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaAct25_code_eq tierCMetaAct25_tree_size tierCMetaActPlaceable25 (by decide))
    (by rfl_kernel) rfl rfl rfl
    (by simpa only [tierCAllocatorVm_metaAct_context] using
      (blk_target_ext_zero (lib := tierCMetaActLib25) (pl := tierCMetaActPl25)
        (r := { off := 716, kind := .ldst64Lo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl

/-- Activation of the first metadata page sets the list head and retires
one available page. All operations are original CPU instructions. -/
theorem tierCAllocatorVm_meta_activate_first [RlpTierCHeapPlaced] (s0 : State)
    (ap count head next : BitVec 64)
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = ap) :
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (tierCMetaActPl25.base + 708#64) s0
      (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
        ((nestedMpl.ρ "__malloc_context" + 56#64) ↦₆₄ head) ∗
        ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ 0#64) ∗
        ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ next))
      (sepPost (fun sf => sf.readReg64 .x0 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x21 = ap ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ (count - 1#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 56#64) ↦₆₄ ap) ∗
          ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ 0#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ (ap + 4096#64)))) := by
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step
  have _hp : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
  wp_done

/-- Activation with an existing tail links the new page through the real
old-tail next word. No unrelated metadata byte or VM field changes. -/
theorem tierCAllocatorVm_meta_activate_tail [RlpTierCHeapPlaced] (s0 : State)
    (ap count tail tailNext next : BitVec 64) (hne : tail ≠ 0#64)
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = ap) :
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (tierCMetaActPl25.base + 708#64) s0
      (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
        ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ tail) ∗
        ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ next) ∗
        ((tail + 8#64) ↦₆₄ tailNext))
      (sepPost (fun sf => sf.readReg64 .x0 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x21 = ap ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ (count - 1#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ tail) ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ (ap + 4096#64)) ∗
          ((tail + 8#64) ↦₆₄ ap))) := by
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  wp_str64_cl m3 hm3 hcl2 hcl3
  have _hp : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
  wp_done

/-- The original metadata-header initialization and bump reservation. Saved
slow-path registers are restored from their actual stack words; the fresh
slot begins at page+24 and the remaining bump range begins at page+64. -/
theorem tierCAllocatorVm_meta_initialize [RlpTierCHeapPlaced] (s0 : State)
    (ap secret tail oldSecret oldAvail oldCount saved21 saved22 saved23 saved24 : BitVec 64)
    (oldSlots : BitVec 32)
    (hpc : s0.pc = tierCMetaActPl25.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = ap) :
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (tierCMetaActPl25.base + 632#64) s0
      (((nestedMpl.ρ "__malloc_context") ↦₆₄ secret) ∗
        ((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ oldAvail) ∗
        ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ oldCount) ∗
        ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ tail) ∗
        (ap ↦₆₄ oldSecret) ∗ ((ap + 16#64) ↦₃₂ oldSlots) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))
      (sepPost (fun sf => sf.readReg64 .x19 = ap + 24#64 ∧
        sf.readReg64 .x20 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x21 = saved21 ∧ sf.readReg64 .x22 = saved22 ∧
        sf.readReg64 .x23 = saved23 ∧ sf.readReg64 .x24 = saved24 ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context") ↦₆₄ secret) ∗
          ((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ (ap + 64#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ 100#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ ap) ∗
          (ap ↦₆₄ secret) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
          ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
          ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_step; wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  wp_str32_cl m3 hm3 hcl2 hcl3
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  have _hp : m4.perm = s0.mem.perm := hm4.trans (hm3.trans (hm2.trans hm1))
  wp_done

end CaseStudies.AlloyRlp.Proofs
