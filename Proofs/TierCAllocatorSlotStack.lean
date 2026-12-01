module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotResult
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Reframe arbitrary incoming stack words for the actual save instructions.
The array decomposition follows upstream PlacedAllocSlotProof's private
pointsToWords64_12_eq_slotSaved proof, using the actual local word bundles. -/
theorem tierCAllocator_pointsToWords64_saved
    (sp0 : BitVec 64) (ws : List (BitVec 64)) (hLen : ws.length = 12) :
    ∃ u29 u30 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 : BitVec 64,
      ((sp0 - BitVec.ofNat 64 (8 * 12)) ↦₆₄* ws) =
        (tierCSlotSaved8 sp0 u29 u30 u21 u22 u23 u24 u25 u26 ∗
         tierCSlotSaved4 sp0 u19 u20 u27 u28) := by
  rcases ws with _ | ⟨u29, _ | ⟨u30, _ | ⟨u19, _ | ⟨u20, _ | ⟨u21, _ | ⟨u22,
    _ | ⟨u23, _ | ⟨u24, _ | ⟨u25, _ | ⟨u26, _ | ⟨u27, _ | ⟨u28, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hLen
  refine ⟨u29, u30, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, ?_⟩
  change _ = (SlotSaved8 _ _ _ _ _ _ _ _ _ ∗ SlotSaved4 _ _ _ _ _)
  rw [sepConj_comm (SlotSaved8 _ _ _ _ _ _ _ _ _), ← slotSaved12_eq_8_4]
  simp only [SlotSaved12, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have h1 : sp0 - 96#64 + 8#64 = sp0 - 88#64 := by bv_omega
  have h2 : sp0 - 88#64 + 8#64 = sp0 - 80#64 := by bv_omega
  have h3 : sp0 - 80#64 + 8#64 = sp0 - 72#64 := by bv_omega
  have h4 : sp0 - 72#64 + 8#64 = sp0 - 64#64 := by bv_omega
  have h5 : sp0 - 64#64 + 8#64 = sp0 - 56#64 := by bv_omega
  have h6 : sp0 - 56#64 + 8#64 = sp0 - 48#64 := by bv_omega
  have h7 : sp0 - 48#64 + 8#64 = sp0 - 40#64 := by bv_omega
  have h8 : sp0 - 40#64 + 8#64 = sp0 - 32#64 := by bv_omega
  have h9 : sp0 - 32#64 + 8#64 = sp0 - 24#64 := by bv_omega
  have h10 : sp0 - 24#64 + 8#64 = sp0 - 16#64 := by bv_omega
  have h11 : sp0 - 16#64 + 8#64 = sp0 - 8#64 := by bv_omega
  have h96 : BitVec.ofNat 64 (8 * 12) = 96#64 := rfl
  rw [h96, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- Open exactly the original caller's240byte scratch, with no initial
byte-value assumption. The real prologue overwrites the twelve saved words. -/
theorem tierCAllocator_slot_stack_open (s0 : State) :
    stackFrame s0 240 =
      (∃∗ ws : List (BitVec 64), ⌜ws.length = 12⌝ ∗
        ((s0.sp - 96#64) ↦₆₄* ws) ∗ stackFrameAt (s0.sp - 96#64) 144) := by
  rw [show stackFrame s0 240 = stackFrameAt s0.sp 240 by
    rw [stackFrameAt_eq_memRegion s0.sp 240 (by decide)]]
  rw [show (240 : Nat) = 96 + 144 by rfl, stackFrameAt_split s0.sp 96 144,
    show (96 : Nat) = 8 * 12 from rfl, stackFrameAt_eq_exists_pointsToWords64 s0.sp 12]
  simp only [sepExists_sepConj_left, sepConj_assoc]

end CaseStudies.AlloyRlp.Proofs
