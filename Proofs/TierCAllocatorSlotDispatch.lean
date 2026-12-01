module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotDispatchMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotDispatch 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [48 → 64]

abbrev tierCSlotExtraSaved (sp r19 r20 r27 r28 : BitVec 64) : SepProp :=
  ((sp + 16#64) ↦₆₄ r19) ∗ ((sp + 24#64) ↦₆₄ r20) ∗
  ((sp + 80#64) ↦₆₄ r27) ∗ ((sp + 88#64) ↦₆₄ r28)

/-- The actual null active-head branch reaches the group prologue. -/
theorem tierCAllocatorVm_slot_empty [RlpTierCHeapPlaced]
    (s : State) (F : SepProp)
    (hpc : s.pc = tierCSlotDispatchPl26.base + 48#64) (hrun : s.status = .Running)
    (h2 : s.readReg64 .x2 = 0#64) :
    SepWP (tierCSlotDispatchPC26.rebase tierCSlotDispatchPl26.base (fun _ => none))
      (tierCSlotDispatchPl26.base + 632#64) s F
      (sepPost (fun sf => sf.sp = s.sp ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        ∀ r, sf.readReg64 r = s.readReg64 r) F) := by
  wp_step
  apply SepWP.done
  · rfl
  · exact hrun
  · exact ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩,
      Entails.refl _⟩

/-- The actual nonempty available-mask dispatch changes no memory or resources. -/
theorem tierCAllocatorVm_slot_available [RlpTierCHeapPlaced]
    (s : State) (m : BitVec 64) (bs : List (BitVec 8)) (av : BitVec 32)
    (hLen : bs.length = 40)
    (hAv : pack32 (bs.getD 24 0#8) (bs.getD 25 0#8)
      (bs.getD 26 0#8) (bs.getD 27 0#8) = av)
    (hNe : m ≠ 0#64) (hAvNe : av ≠ 0#32)
    (hpc : s.pc = tierCSlotDispatchPl26.base + 48#64) (hrun : s.status = .Running)
    (h2 : s.readReg64 .x2 = m) :
    SepWP (tierCSlotDispatchPC26.rebase tierCSlotDispatchPl26.base (fun _ => none))
      (tierCSlotDispatchPl26.base + 520#64) s (m ↦ₛ bs)
      (sepPost (fun sf => sf.sp = s.sp ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.readReg32 .x0 = av ∧
        ∀ r, r ≠ .x0 → sf.readReg64 r = s.readReg64 r) (m ↦ₛ bs)) := by
  have hAv64 : BitVec.zeroExtend 64 av ≠ 0#64 := by
    intro hz
    have ht := congrArg (BitVec.truncate 32) hz
    apply hAvNe
    simpa using ht
  wp_step
  wp_step
  wp_step
  apply SepWP.done
  · simp only [arm64_norm, beq_iff_eq, hAv64, not_false_eq_true, ↓reduceIte]
  · exact hrun
  · refine ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩,
      Entails.refl _⟩
    · simp only [arm64_norm]
    · intro r hr
      simp only [arm64_norm, State.readReg64_writeReg64_ne _ _ _ _ hr]

/-- The actual zero available-mask dispatch saves the four additional registers
before entering the drained/rotation logic. Writes preserve every permission. -/
theorem tierCAllocatorVm_slot_drained [RlpTierCHeapPlaced]
    (s : State) (m : BitVec 64) (bs : List (BitVec 8))
    (u19 u20 u27 u28 : BitVec 64) (hLen : bs.length = 40)
    (hAv : pack32 (bs.getD 24 0#8) (bs.getD 25 0#8)
      (bs.getD 26 0#8) (bs.getD 27 0#8) = 0#32)
    (hNe : m ≠ 0#64)
    (hpc : s.pc = tierCSlotDispatchPl26.base + 48#64) (hrun : s.status = .Running)
    (hsp : s.spAligned = true) (h2 : s.readReg64 .x2 = m) :
    SepWP (tierCSlotDispatchPC26.rebase tierCSlotDispatchPl26.base (fun _ => none))
      (tierCSlotDispatchPl26.base + 68#64) s
      (tierCSlotExtraSaved s.sp u19 u20 u27 u28 ∗ (m ↦ₛ bs))
      (sepPost (fun sf => sf.sp = s.sp ∧ sf.mem.perm = s.mem.perm ∧ sf.brk = s.brk ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.readReg32 .x0 = 0#32 ∧
        ∀ r, r ≠ .x0 → sf.readReg64 r = s.readReg64 r)
        (tierCSlotExtraSaved s.sp (s.readReg64 .x19) (s.readReg64 .x20)
          (s.readReg64 .x27) (s.readReg64 .x28) ∗ (m ↦ₛ bs))) := by
  simp only [tierCSlotExtraSaved, sepConj_assoc]
  wp_steps 3
  wp_stp64_perm m1 hm1
  wp_stp64_perm m2 hm2
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨⟨rfl, hm2.trans hm1, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩,
      Entails.refl _⟩
    · simp only [arm64_norm]
    · intro r hr
      simp only [arm64_norm, State.readReg64_writeReg64_ne _ _ _ _ hr]

end CaseStudies.AlloyRlp.Proofs
