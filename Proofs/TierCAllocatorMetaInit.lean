module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaErrno

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaInitMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaInit 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [92 → 216]
gen_placed_odd_sites tierCMetaInitPC25 tierCMetaInitLib25 tierCMetaInitTree25
  tierCMetaInit25_code_eq tierCMetaInit25_tree_size
  via_placement tierCMetaInitPl25 tierCMetaInitPlaceable25 [204 → 204]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaInit_libc [RlpTierCHeapPlaced] :
    tierCMetaInitPl25.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaInitPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaInit_context [RlpTierCHeapPlaced] :
    tierCMetaInitPl25.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaInitPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCMetaInitPC25_rebase_fetch_0xc0 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaInitPC25.rebase b X).fetch (b + 192#64) =
      some (.addSubImm .W64 .ADD .x0 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000280#32) (r :=
    { off := 192, kind := .addLo12, sym := "__malloc_context" }) tierCMetaInitPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaInit25_code_eq tierCMetaInit25_tree_size tierCMetaInitPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaInit_context] using
      (blk_target_ext_zero (lib := tierCMetaInitLib25) (pl := tierCMetaInitPl25)
        (r := { off := 192, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaInit_memcpy [RlpTierCHeapPlaced] :
    tierCMetaInitPl25.base + 160#64 +
      (tierCMetaInitPl25.ρ "memcpy" - tierCMetaInitPl25.base - 160#64) = nestedMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : tierCMetaInitPl25.ρ "memcpy" = nestedMpl.base 19 := by
    simp [tierCMetaInitPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The original lazy-init setup saves X21/X22, computes its fallback secret
with wrapping multiplication, loads the real libc auxv pointer and reaches
the actual first tag read. No allocator or syscall is involved. -/
theorem tierCAllocatorVm_meta_init_setup [RlpTierCHeapPlaced] (s0 : State)
    (auxv old saved21 saved22 : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0
      (((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 72#64) ↦₆₄ old))
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧ sf.readReg64 .x19 = 0#64 ∧
        sf.readReg64 .x21 = s0.sp + 72#64 ∧ sf.readReg64 .x22 = nestedMpl.ρ "__libc" ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved
          (((s0.writeReg64 .x19 0#64).writeReg64 .x21 (s0.sp + 72#64)).writeReg64
            .x22 (nestedMpl.ρ "__libc")) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
          ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 72#64) ↦₆₄ ((s0.sp + 72#64) * 1103515245#64)))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  iterate 6 wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_done

/-- One arbitrary nonzero/non-random auxv entry takes the real skip backedge,
with exact 16-byte offset advance and unchanged memory/VM/process state. -/
theorem tierCAllocatorVm_meta_auxv_skip [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset tag : BitVec 64) (hzero : tag ≠ 0#64) (hrandom : tag ≠ 25#64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0 ((auxv + offset) ↦₆₄ tag)
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧ sf.readReg64 .x19 = offset + 16#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved (s0.writeReg64 .x19 (offset + 16#64)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((auxv + offset) ↦₆₄ tag)) := by
  have hne25 : (tag - 25#64 == 0#64) = false := by
    apply beq_false_of_ne
    intro he
    apply hrandom
    bv_arith
  simp only [Reg.x0, Reg.x19] at hx0 hx19
  iterate 5 wp_step
  wp_done

/-- The actual AT_RANDOM dispatch reaches the copy setup with no writes. -/
theorem tierCAllocatorVm_meta_auxv_random [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 140#64) s0 ((auxv + offset) ↦₆₄ 25#64)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((auxv + offset) ↦₆₄ 25#64)) := by
  simp only [Reg.x0, Reg.x19] at hx0 hx19
  iterate 5 wp_step
  wp_done

/-- The real copy setup passes exactly eight bytes from random-pointer+8 to
the lazy-init scratch secret and enters the original stock memcpy block. -/
theorem tierCAllocatorVm_meta_auxv_copy_entry [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset random dest : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 140#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset)
    (hx21 : s0.readReg64 .x21 = dest) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (nestedMpl.base 19) s0 ((auxv + offset + 8#64) ↦₆₄ random)
      (sepPost (fun sf => sf.readReg64 .x0 = dest ∧ sf.readReg64 .x1 = random + 8#64 ∧
        sf.readReg64 .x2 = 8#64 ∧ sf.readReg64 .lr = tierCMetaInitPl25.base + 164#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((auxv + offset + 8#64) ↦₆₄ random)) := by
  simp only [Reg.x0, Reg.x19, Reg.x21] at hx0 hx19 hx21
  iterate 6 wp_step
  wp_done

/-- The actual memcpy return reloads auxv from libc and advances one pair.
No VM field or borrowed source byte is changed on the caller backedge. -/
theorem tierCAllocatorVm_meta_auxv_copy_resume [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 164#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = offset) (hx22 : s0.readReg64 .x22 = nestedMpl.ρ "__libc") :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0 ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv)
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧ sf.readReg64 .x19 = offset + 16#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved (s0.writeReg64 .x19 (offset + 16#64)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv)) := by
  simp only [Reg.x19, Reg.x22] at hx19 hx22
  wp_step; wp_step
  wp_done

/-- The terminating auxv tag commits the actual scratch secret and init flag,
restores the lazy-init saved registers and rejoins the original fast dispatch. -/
theorem tierCAllocatorVm_meta_init_commit [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset secret oldSecret saved21 saved22 : BitVec 64) (oldFlag : BitVec 32)
    (hpc : s0.pc = tierCMetaInitPl25.base + 172#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 28#64) s0
      (((auxv + offset) ↦₆₄ 0#64) ∗ (nestedMpl.ρ "__malloc_context" ↦₆₄ oldSecret) ∗
        ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ oldFlag) ∗
        ((s0.sp + 72#64) ↦₆₄ secret) ∗ ((s0.sp + 32#64) ↦₆₄ saved21) ∗
        ((s0.sp + 40#64) ↦₆₄ saved22))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        CalleeSavedPreserved ((s0.writeReg64 .x21 saved21).writeReg64 .x22 saved22) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((auxv + offset) ↦₆₄ 0#64) ∗ (nestedMpl.ρ "__malloc_context" ↦₆₄ secret) ∗
          ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
          ((s0.sp + 72#64) ↦₆₄ secret) ∗ ((s0.sp + 32#64) ↦₆₄ saved21) ∗
          ((s0.sp + 40#64) ↦₆₄ saved22))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  iterate 6 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str32_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_done

end CaseStudies.AlloyRlp.Proofs
