module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFast
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaMprotect

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaReuseMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaReuse 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [368 → 372, 528 → 544, 564 → 564, 584 → 592, 636 → 648, 652 → 668]

/-- Both real available-page reuse edges perform the hardware alignment test
and reach the original RW-promotion setup. The caller context pointer differs
between the normal dispatch and the rejected-brk dispatch. -/
theorem tierCAllocatorVm_meta_reuse [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64) (off : Nat) (hoff : off = 528 ∨ off = 652)
    (hal : 4096 ∣ ap.toNat)
    (hpc : s0.pc = tierCMetaReusePl25.base + BitVec.ofNat 64 off)
    (hrun : s0.status = .Running)
    (hctx : s0.readReg64 (if off = 528 then .x0 else .x1) = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (tierCMetaReusePl25.base + 548#64) s0
      ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap)
      (sepPost (fun sf => sf.readReg64 .x21 = ap ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved (s0.writeReg64 .x21 ap) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap)) := by
  have hmask : ap &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change ap.toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd hal
  rcases hoff with rfl | rfl
  all_goals
    simp [Reg.x0, Reg.x1, Reg.x24] at hctx hx24
    wp_steps
    wp_done

/-- The actual returned promotion's CBZ. A zero result from the real wrapper
reaches metadata initialization; arbitrary nonzero W0 reaches errno lookup.
This dispatch neither changes nor assumes a VM permission policy. -/
theorem tierCAllocatorVm_meta_promote_dispatch [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCMetaReusePl25.base + 564#64) (hrun : s0.status = .Running) :
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (tierCMetaReusePl25.base + (if s0.readReg32 .x0 = 0#32 then 672#64 else 568#64)) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk) emp) := by
  by_cases hz : s0.readReg32 .x0 = 0#32
  · have hc : (BitVec.zeroExtend 64 ((s0.readReg64 (.gpr 0#5)).truncate 32) == 0#64) = true := by
      change (s0.readReg64 (.gpr 0#5)).truncate 32 = 0#32 at hz
      rw [hz]
      rfl
    wp_step
    simp only [hz, ↓reduceIte]
    wp_done
  · have hc : (BitVec.zeroExtend 64 ((s0.readReg64 (.gpr 0#5)).truncate 32) == 0#64) = false := by
      change (s0.readReg64 (.gpr 0#5)).truncate 32 ≠ 0#32 at hz
      apply beq_false_of_ne
      intro he
      apply hz
      have ht := congrArg (BitVec.truncate 32) he
      simpa using ht
    wp_step
    simp only [hz, ↓reduceIte]
    wp_done

/-- Ordinary metadata slow-path failure restores all slow saved registers
and returns the unchanged reserved-slot register. In the actual empty-list
entry that register is zero. No link clear or page write occurs here. -/
theorem tierCAllocatorVm_meta_slow_failure [RlpTierCHeapPlaced] (s0 : State)
    (saved19 saved20 saved21 saved22 saved23 saved24 savedFp ret : BitVec 64)
    (hpc : s0.pc = tierCMetaReusePl25.base + 584#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = 0#64) :
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none)) ret s0
      ((s0.sp ↦₆₄ savedFp) ∗ ((s0.sp + 8#64) ↦₆₄ ret) ∗
        ((s0.sp + 16#64) ↦₆₄ saved19) ∗ ((s0.sp + 24#64) ↦₆₄ saved20) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved (((((((s0.writeReg64 .x19 saved19).writeReg64 .x20 saved20).writeReg64 .x21 saved21).writeReg64 .x22 saved22).writeReg64 .x23 saved23).writeReg64 .x24 saved24).writeReg64 .fp savedFp) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((s0.sp ↦₆₄ savedFp) ∗ ((s0.sp + 8#64) ↦₆₄ ret) ∗
          ((s0.sp + 16#64) ↦₆₄ saved19) ∗ ((s0.sp + 24#64) ↦₆₄ saved20) ∗
          ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
          ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x19] at hx19
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
