module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem nestedChildFree_call [RlpTierCHeapPlaced] :
    nestedChildPl10.base + 780#64 +
      (nestedChildPl10.ρ "free" - nestedChildPl10.base - 780#64) = nestedMpl.base 21 := by
  have hl : lookupBlockSym "free" alloyRlpTierCHeapMultiLib.blocks = some (21, 0) := by decide
  have ha : nestedChildPl10.ρ "free" = nestedMpl.base 21 := by
    simp [nestedChildPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Error cleanup loads the original RawVec pointer and calls the real stock
free entry. The private advanced input cursor is never passed to free. -/
theorem nestedChild_free_request [RlpTierCHeapPlaced] (s0 : State) (data : BitVec 64)
    (hpc : s0.pc = nestedChildPl10.base + 776#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedMpl.base 21) s0
      ((s0.sp + 8#64) ↦₆₄ data)
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧
        sf.readReg64 .lr = nestedChildPl10.base + 784#64 ∧ nestedChildCleanupStable s0 sf)
        ((s0.sp + 8#64) ↦₆₄ data)) := by
  unfold nestedChildCleanupStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The zero-capacity branch returns through the common epilogue without
calling an allocator or reading the dangling data pointer. -/
theorem pure_nestedChild_skip_free [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedChildPl10.base + 772#64) (hrun : s0.status = .Running)
    (_hsp : s0.spAligned = true) (hx8 : s0.readReg64 .x8 = 0#64) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 616#64) s0 emp
      (sepPost (nestedChildCleanupStable s0) emp) := by
  simp only [Reg.x8] at hx8
  unfold nestedChildCleanupStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
