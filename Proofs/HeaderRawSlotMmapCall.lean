module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootAfterMmap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_slot_mmap_target [RlpRawPlaced] :
    rawPl26.base + 1108#64 + (rawPl26.ρ "__mmap" - rawPl26.base - 1108#64) =
      rawPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have ha : rawPl26.ρ "__mmap" = rawPl33.base := by
    simp [rawPl26, rawPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

theorem raw_slot_mmap_call_prep [RlpRawPlaced]
    (s : State) (len : Nat) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_mmap_go) (hrun : s.status = .Running)
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 len) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl33.base) s Frame
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 len ∧
        sf.readReg32 .x2 = 3#32 ∧
        sf.readReg32 .x3 = 0x22#32 ∧
        sf.readReg32 .x4 = BitVec.allOnes 32 ∧
        sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .lr = rawPl26.base + allocSlotOff_after_mmap ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x30 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  dsimp only [allocSlotOff_mmap_go, allocSlotOff_after_mmap] at hpc ⊢
  wp_sym_steps
  refine SepWP.done (by simp) (by simp [hrun]) ⟨by simp [hrun], by simp,
    by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, by simp,
    by simp [State.readReg32], by simp [State.readReg32], by simp [State.readReg32],
    by simp, by simp, fun r r0 r1 r2 r3 r4 r5 r30 => ?_, rfl⟩
  simp only [State.readReg64_setPC,
    State.readReg64_writeReg64_ne _ _ _ _ r30, State.readReg64_writeReg64_ne _ _ _ _ r0,
    State.readReg64_writeReg64_ne _ _ _ _ r2, State.readReg64_writeReg64_ne _ _ _ _ r3,
    State.readReg64_writeReg64_ne _ _ _ _ r4, State.readReg64_writeReg64_ne _ _ _ _ r5,
    State.readReg64_writeReg64_ne _ _ _ _ r1]

/-- The real RW mmap call from malloc, with exact physical conservation
and the unchanged normal/terminal spatial result of the actual wrapper. -/
theorem raw_slot_mmap_call [RlpRawPlaced] (s0 : State)
    (tp : BitVec 64) (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2)
    (hpc : s0.pc = rawPl33.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx0 : s0.readReg64 .x0 = 0#64) (hx1 : (s0.readReg64 .x1).toNat = rawLen)
    (hx2 : s0.readReg32 .x2 = 3#32) (hx3 : s0.readReg32 .x3 = 0x22#32)
    (hx4 : s0.readReg32 .x4 = BitVec.allOnes 32) (hx5 : s0.readReg64 .x5 = 0#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (Q ⊢ (rawAllocatorMmapRwSpec tp errnoVal rawLen).post () s0 sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapRwSpec tp errnoVal rawLen).onOom () s0 sf) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (spec := rawVmPhysicalSpec (rawAllocatorMmapRwSpec tp errnoVal rawLen))
    (by decide : 33 < alloyRlpTierCHeapMultiLib.blocks.length)
    (rawAllocator_mmapRw_physical_ok tp errnoVal rawLen hpos hmax)
    (P := rawPC26.rebase rawPl26.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  have hex : SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapRwSpec tp errnoVal rawLen).post () s0 sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapRwSpec tp errnoVal rawLen).onOom () s0 sf) := by
    refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
      hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
    · intro R hm
      simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapRwSpec,
        hcl, htp, hx0, hx1, hx2, hx3, hx4, hx5, sepConj_assoc] using hm
    · intro R sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapRwSpec] at hm
    · intro R code sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapRwSpec] at hm
    · intro sf hpcf hrunf hspf hcsf
      simp only [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_emp]
      apply SepWP.pure_elim
      intro hphys
      apply SepWP.done hpcf hrunf
      exact ⟨hspf, hcsf, hphys, Entails.refl _⟩
    · intro R sf hs hm
      simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_assoc] using hm
  exact SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl hex
    (fun _ _ _ _ hc ⟨hs, hcs, hp, hQ⟩ => ⟨hs, hcs, hp, hc, hQ⟩)


end CaseStudies.AlloyRlp.Proofs.Raw
