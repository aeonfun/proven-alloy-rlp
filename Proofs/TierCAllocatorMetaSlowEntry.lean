module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReuse

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaSlowMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaSlow 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [228 → 280]
gen_placed_odd_sites tierCMetaSlowPC25 tierCMetaSlowLib25 tierCMetaSlowTree25
  tierCMetaSlow25_code_eq tierCMetaSlow25_tree_size
  via_placement tierCMetaSlowPl25 tierCMetaSlowPlaceable25 [228 → 244]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaSlow_libc [RlpTierCHeapPlaced] :
    tierCMetaSlowPl25.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaSlowPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

/-- The real slow entry saves its additional registers, reads the actual libc
page size, proves the allocator uses 4096, and dispatches an exhausted page
range to reserve/lazy-query/growth from the exact context brk word. All machine
arithmetic is wrapping, and no syscall or allocator premise is used here. -/
theorem tierCAllocatorVm_meta_slow_entry [RlpTierCHeapPlaced] (s0 : State)
    (brk saved21 saved22 saved23 saved24 : BitVec 64)
    (hpc : s0.pc = tierCMetaSlowPl25.base + 228#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context") :
    let grow := brk ≠ BitVec.allOnes 64 ∧ brk ≠ 0#64
    SepWP (tierCMetaSlowPC25.rebase tierCMetaSlowPl25.base (fun _ => none))
      (tierCMetaSlowPl25.base +
        (if brk = BitVec.allOnes 64 then 324#64 else if brk = 0#64 then 424#64 else 284#64)) s0
      (((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        ((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ 0#64) ∗
        ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ brk) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))
      (sepPost (fun sf => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x21 = brk ∧ sf.readReg64 .x24 = 4096#64 ∧
        sf.readReg64 .x22 = (if grow then brk + 4096#64 else s0.readReg64 .x22) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved
          (((s0.writeReg64 .x21 brk).writeReg64 .x22
            (if grow then brk + 4096#64 else s0.readReg64 .x22)).writeReg64 .x24 4096#64) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ 0#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ brk) ∗
          ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 48#64) ↦₆₄ s0.readReg64 .x23) ∗
          ((s0.sp + 56#64) ↦₆₄ s0.readReg64 .x24))) := by
  dsimp only
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x1] at hx1
  wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  by_cases hneg : brk = BitVec.allOnes 64
  · subst brk
    wp_steps
    wp_done
  · by_cases hzero : brk = 0#64
    · subst brk
      wp_steps
      wp_done
    · have hinc : (brk + 1#64 == 0#64) = false := by
        apply beq_false_of_ne
        intro he
        apply hneg
        change brk = 18446744073709551615#64
        bv_arith
      simp only [hneg, hzero, ↓reduceIte]
      wp_steps
      wp_done

/-- Existing available metadata pages bypass brk entirely at the original
slow dispatch, after the same checked page-size read and register saves. -/
theorem tierCAllocatorVm_meta_slow_reuse_entry [RlpTierCHeapPlaced] (s0 : State)
    (count saved21 saved22 saved23 saved24 : BitVec 64)
    (hcount : count ≠ 0#64)
    (hpc : s0.pc = tierCMetaSlowPl25.base + 228#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context") :
    SepWP (tierCMetaSlowPC25.rebase tierCMetaSlowPl25.base (fun _ => none))
      (tierCMetaSlowPl25.base + 652#64) s0
      (((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        ((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))
      (sepPost (fun sf => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x24 4096#64) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
            ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 48#64) ↦₆₄ s0.readReg64 .x23) ∗
          ((s0.sp + 56#64) ↦₆₄ s0.readReg64 .x24))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x1] at hx1
  wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_steps
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_done

end CaseStudies.AlloyRlp.Proofs
