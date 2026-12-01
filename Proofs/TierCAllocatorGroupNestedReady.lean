module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedPrepare
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage5

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The actual parent call prepared by the machine has an in-range class,
a fitting request, and a strictly smaller remaining recursion depth. Memory,
physical capacity, original tables and all other caller resources survive.
This theorem reaches the real recursive entry, without assuming its body. -/
theorem tierCAllocatorVm_group_nested_ready [RlpTierCHeapPlaced]
    (s : State) (sc cnt : Nat) (F : SepProp)
    (hsc : sc < 48) (hv : ValidNestedCnt sc cnt)
    (hpc : s.pc = tierCGroupNestedPl26.base + 1636#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx26 : s.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses) :
    let pSc := sizeToClassUnits (cnt * sizeClass sc)
    let needed := cnt * slotStride sc + 12
    SepWP (tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none))
      tierCGroupNestedPl26.base s
      ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
        (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ F)
      (fun sf Q => pSc < 48 ∧ sc < pSc ∧ needed ≤ nominalSlotCap pSc ∧
        allocSlotDepthBound pSc < allocSlotDepthBound sc ∧
        sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ PureStatePres s sf ∧
        sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg32 .x0 = BitVec.ofNat 32 pSc ∧
        (sf.readReg64 .x1).toNat = needed ∧
        sf.readReg32 .x25 = BitVec.ofNat 32 pSc ∧
        sf.readReg64 .lr = tierCGroupNestedPl26.base + 1772#64 ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x25 → r ≠ .lr → sf.readReg64 r = s.readReg64 r) ∧
        (Q ⊢ (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
          (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ F))
      (fun _ => ⌜False⌝) := by
  dsimp only
  obtain ⟨_, _, hlt, h24, hneed, hdepth⟩ := nestedParentSc_spec hsc hv
  refine SepWP.mono (tierCAllocatorVm_group_nested_prepare s sc cnt F hsc hv hpc hrun hx0 hx26) ?_
  rintro sf Q _ _ ⟨_, hsp, hal, hpsp, hmem, hphys, h0, h1, h25, hlr, hr, he⟩
  refine ⟨by omega, hlt, hneed, hdepth, hsp, hal, hpsp, hmem, hphys, h0, ?_, h25, hlr, hr, he⟩
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have hsize := hv.2.2.1
  omega

end CaseStudies.AlloyRlp.Proofs
