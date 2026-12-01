module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowth

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaNextMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaNext 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [296 → 320, 468 → 472, 508 → 524]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaNext_context [RlpTierCHeapPlaced] :
    tierCMetaNextPl25.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaNextPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCMetaNextPC25_rebase_fetch_0x130 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaNextPC25.rebase b X).fetch (b + 304#64) =
      some (.addSubImm .W64 .ADD .x0 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000280#32) (r :=
    { off := 304, kind := .addLo12, sym := "__malloc_context" }) tierCMetaNextPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaNext25_code_eq tierCMetaNext25_tree_size tierCMetaNextPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaNext_context] using
      (blk_target_ext_zero (lib := tierCMetaNextLib25) (pl := tierCMetaNextPl25)
        (r := { off := 304, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaNextPC25_rebase_fetch_0x1fc [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaNextPC25.rebase b X).fetch (b + 508#64) =
      some (.addSubImm .W64 .ADD .x1 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000281#32) (r :=
    { off := 508, kind := .addLo12, sym := "__malloc_context" }) tierCMetaNextPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaNext25_code_eq tierCMetaNext25_tree_size tierCMetaNextPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaNext_context] using
      (blk_target_ext_zero (lib := tierCMetaNextLib25) (pl := tierCMetaNextPl25)
        (r := { off := 508, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

/-- The real first-growth success branch commits both context words and
reaches metadata initialization. Only these owned words are changed. -/
theorem tierCAllocatorVm_meta_grow_commit [RlpTierCHeapPlaced] (s0 : State)
    (newBrk oldCount oldBrk : BitVec 64)
    (hpc : s0.pc = tierCMetaNextPl25.base + 296#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = newBrk) (hx22 : s0.readReg64 .x22 = newBrk)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base + 672#64) s0
      (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ oldCount) ∗
        ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ oldBrk))
      (sepPost (fun sf => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x0 = 1#64 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ 1#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ newBrk))) := by
  simp only [Reg.x0, Reg.x22, Reg.x20, Reg.x24] at hx0 hx22 hx20 hx24
  wp_step; wp_step
  wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_done

/-- Ordinary first-growth rejection marks brk unusable, reads the exact
available-page count, and dispatches to reserve or reuse without a syscall. -/
theorem tierCAllocatorVm_meta_grow_reject [RlpTierCHeapPlaced] (s0 : State)
    (count oldBrk : BitVec 64)
    (hpc : s0.pc = tierCMetaNextPl25.base + 296#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hne : s0.readReg64 .x22 ≠ s0.readReg64 .x0)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base + (if count = 0#64 then 324#64 else 528#64)) s0
      (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
        ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ oldBrk))
      (sepPost (fun sf => sf.readReg64 .x0 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x1 = count ∧ sf.readReg64 .x2 = BitVec.allOnes 64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
          ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ BitVec.allOnes 64))) := by
  simp only [Reg.x22, Reg.x0, Reg.x20] at hne hx20
  wp_step; wp_step
  wp_if heq
  · exfalso
    apply hne
    simpa only [arm64_norm] using heq
  · wp_step; wp_step; wp_step
    wp_str64_cl m1 hm1 hcl hcl1
    wp_step
    wp_if hcount
    · have hc : count ≠ 0#64 := by simpa only [arm64_norm] using hcount
      simp only [hc, ↓reduceIte]
      wp_done
    · have hc : count = 0#64 := by simpa only [arm64_norm] using hcount
      simp only [hc, ↓reduceIte]
      wp_done

/-- The second brk result's real CMP/B.NE reaches the guard decommit setup
on success or the exact shared rejection block otherwise. -/
theorem tierCAllocatorVm_meta_lazy_grow_dispatch [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCMetaNextPl25.base + 468#64) (hrun : s0.status = .Running) :
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base +
        (if s0.readReg64 .x22 = s0.readReg64 .x0 then 476#64 else 304#64)) s0 emp
      (sepPost (fun sf => sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x1 = s0.readReg64 .x1) emp) := by
  wp_step; wp_step
  wp_if heq
  · have hc : s0.readReg64 .x22 ≠ s0.readReg64 .x0 := by
      simpa only [arm64_norm] using heq
    simp only [hc, ↓reduceIte]
    wp_done
  · have hc : s0.readReg64 .x22 = s0.readReg64 .x0 := by simpa only [arm64_norm] using heq
    simp only [hc, ↓reduceIte]
    wp_done

end CaseStudies.AlloyRlp.Proofs
