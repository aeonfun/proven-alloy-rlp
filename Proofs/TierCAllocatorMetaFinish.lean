module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaPromote

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The complete original metadata activation suffix, including first-page
or existing-tail linking, header initialization, bump reservation, slot-link
clearing, every saved register and the actual 80-byte frame/RET. All exact VM
fields and process state are preserved under an arbitrary separating frame. -/
theorem tierCAllocatorVm_meta_activate_return [RlpTierCHeapPlaced] (s0 : State)
    (ap secret tail oldSecret oldAvail oldCount count next head tailNext link0 link1 : BitVec 64)
    (saved19 saved20 saved21 saved22 saved23 saved24 savedFp ret : BitVec 64)
    (oldSlots : BitVec 32)
    (hpc : s0.pc = tierCMetaActPl25.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = ap) :
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none)) ret s0
      (((nestedMpl.ρ "__malloc_context") ↦₆₄ secret) ∗
        ((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ oldAvail) ∗
        ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ oldCount) ∗
        ((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ count) ∗
        ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ tail) ∗
        ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ next) ∗
        (if tail = 0#64 then ((nestedMpl.ρ "__malloc_context" + 56#64) ↦₆₄ head)
          else ((tail + 8#64) ↦₆₄ tailNext)) ∗
        (ap ↦₆₄ oldSecret) ∗ ((ap + 16#64) ↦₃₂ oldSlots) ∗
        ((ap + 24#64) ↦₆₄ link0) ∗ ((ap + 32#64) ↦₆₄ link1) ∗
        (s0.sp ↦₆₄ savedFp) ∗ ((s0.sp + 8#64) ↦₆₄ ret) ∗
        ((s0.sp + 16#64) ↦₆₄ saved19) ∗ ((s0.sp + 24#64) ↦₆₄ saved20) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved (((((((s0.writeReg64 .x19 saved19).writeReg64 .x20 saved20).writeReg64
          .x21 saved21).writeReg64 .x22 saved22).writeReg64 .x23 saved23).writeReg64
          .x24 saved24).writeReg64 .fp savedFp) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context") ↦₆₄ secret) ∗
          ((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ (ap + 64#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ 100#64) ∗
          ((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ (count - 1#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 64#64) ↦₆₄ ap) ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ (ap + 4096#64)) ∗
          (if tail = 0#64 then ((nestedMpl.ρ "__malloc_context" + 56#64) ↦₆₄ ap)
            else ((tail + 8#64) ↦₆₄ ap)) ∗
          (ap ↦₆₄ secret) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
          ((ap + 24#64) ↦₆₄ 0#64) ∗ ((ap + 32#64) ↦₆₄ 0#64) ∗
          (s0.sp ↦₆₄ savedFp) ∗ ((s0.sp + 8#64) ↦₆₄ ret) ∗
          ((s0.sp + 16#64) ↦₆₄ saved19) ∗ ((s0.sp + 24#64) ↦₆₄ saved20) ∗
          ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
          ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  by_cases ht : tail = 0#64
  all_goals
    first
    | (subst tail; simp only [beq_self_eq_true, ↓reduceIte];
        wp_str64_cl m3 hm3 hcl2 hcl3; wp_step)
    | (simp only [ht, beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte];
        wp_str64_cl m3 hm3 hcl2 hcl3)
    iterate 4 wp_step
    wp_str64_cl m4 hm4 hcl3 hcl4
    wp_str64_cl m5 hm5 hcl4 hcl5
    wp_step
    wp_str32_cl m6 hm6 hcl5 hcl6
    iterate 7 wp_step
    wp_stp64_cl m7 hm7 hcl6 hcl7
    wp_stp64_cl m8 hm8 hcl7 hcl8
    wp_steps
    have _hp : m8.perm = s0.mem.perm :=
      hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    wp_done

end CaseStudies.AlloyRlp.Proofs
