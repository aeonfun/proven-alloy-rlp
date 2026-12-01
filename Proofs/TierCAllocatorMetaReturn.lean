module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaActivate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaRetMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaRet 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [40 → 88, 220 → 224, 604 → 648]

/-- Shared real metadata epilogue: clear both link words, return the exact
reserved slot, restore the original saved registers and pop the 80-byte frame.
The remaining slot bytes and frame words stay in the arbitrary frame. -/
theorem tierCAllocatorVm_meta_return [RlpTierCHeapPlaced] (s0 : State)
    (slot link0 link1 saved19 saved20 savedFp ret : BitVec 64)
    (hpc : s0.pc = tierCMetaRetPl25.base + 632#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx19 : s0.readReg64 .x19 = slot) :
    SepWP (tierCMetaRetPC25.rebase tierCMetaRetPl25.base (fun _ => none)) ret s0
      ((slot ↦₆₄ link0) ∗ ((slot + 8#64) ↦₆₄ link1) ∗
        (s0.sp ↦₆₄ savedFp) ∗ ((s0.sp + 8#64) ↦₆₄ ret) ∗
        ((s0.sp + 16#64) ↦₆₄ saved19) ∗ ((s0.sp + 24#64) ↦₆₄ saved20))
      (sepPost (fun sf => sf.readReg64 .x0 = slot ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved (((s0.writeReg64 .x19 saved19).writeReg64 .x20 saved20).writeReg64 .fp savedFp) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((slot ↦₆₄ 0#64) ∗ ((slot + 8#64) ↦₆₄ 0#64) ∗
          (s0.sp ↦₆₄ savedFp) ∗ ((s0.sp + 8#64) ↦₆₄ ret) ∗
          ((s0.sp + 16#64) ↦₆₄ saved19) ∗ ((s0.sp + 24#64) ↦₆₄ saved20))) := by
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [Reg.x19] at hx19
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_steps
  wp_done

/-- The bump path consumes exactly one metadata slot and reaches the common
link-clearing epilogue. Its counter arithmetic has actual wrapping semantics. -/
theorem tierCAllocatorVm_meta_bump [RlpTierCHeapPlaced] (s0 : State)
    (slot count : BitVec 64) (hne : count ≠ 0#64)
    (hpc : s0.pc = tierCMetaActPl25.base + 604#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context")
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    SepWP (tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (tierCMetaActPl25.base + 632#64) s0
      (((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ slot) ∗
        ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ count))
      (sepPost (fun sf => sf.readReg64 .x19 = slot ∧
        sf.readReg64 .x20 = nestedMpl.ρ "__malloc_context" ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved ((s0.writeReg64 .x19 slot).writeReg64 .x20
          (nestedMpl.ρ "__malloc_context")) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 24#64) ↦₆₄ (slot + 40#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ (count - 1#64)))) := by
  simp only [Reg.x1, Reg.x20] at hx1 hx20
  wp_step; wp_step
  simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  wp_step; wp_step; wp_step; wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_done

/-- An exhausted bump range takes the original slow-path edge, without
changing even one byte or VM field. -/
theorem tierCAllocatorVm_meta_bump_empty [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCMetaRetPl25.base + 604#64) (hrun : s0.status = .Running)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context") :
    SepWP (tierCMetaRetPC25.rebase tierCMetaRetPl25.base (fun _ => none))
      (tierCMetaRetPl25.base + 228#64) s0
      ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ 0#64)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        ((nestedMpl.ρ "__malloc_context" + 32#64) ↦₆₄ 0#64)) := by
  simp only [Reg.x1] at hx1
  wp_steps
  wp_done

/-- Singleton free-list pop clears the actual context head and reaches the
same real epilogue. The slot is still owned, ready for link clearing. -/
theorem tierCAllocatorVm_meta_pop_singleton [RlpTierCHeapPlaced] (s0 : State)
    (slot : BitVec 64)
    (hpc : s0.pc = tierCMetaRetPl25.base + 40#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context")
    (hx19 : s0.readReg64 .x19 = slot) :
    SepWP (tierCMetaRetPC25.rebase tierCMetaRetPl25.base (fun _ => none))
      (tierCMetaRetPl25.base + 632#64) s0
      (((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ slot) ∗
        ((slot + 8#64) ↦₆₄ slot))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
          ((slot + 8#64) ↦₆₄ slot))) := by
  simp only [Reg.x1, Reg.x19] at hx1 hx19
  wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step
  wp_done

end CaseStudies.AlloyRlp.Proofs
