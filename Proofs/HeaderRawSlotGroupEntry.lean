module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotSlowReturn
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

gen_placed_odd_sites rawPC26 rawLib26 rawTree26 raw26_code_eq raw26_tree_size
  via_placement rawPl26 rawPlaceable26 [640 → 640]

@[simp, arm64_norm] theorem raw_slot_add_644_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 644#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 26#5)
        ((lo12Of (rawPl26.ρ "__malloc_size_classes")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 644, kind := .addLo12, sym := "__malloc_size_classes"})
    (w := 0x91000340#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm, wp_norm] theorem raw_slot_meta_target [RlpRawPlaced] :
    rawPl26.base + 660#64 + (rawPl26.ρ "__malloc_alloc_meta" - rawPl26.base - 660#64) =
      rawPl25.base := by
  have hl : lookupBlockSym "__malloc_alloc_meta" alloyRlpTierCHeapMultiLib.blocks = some (25, 0) := by decide
  have ha : rawPl26.ρ "__malloc_alloc_meta" = rawPl25.base := by
    simp [rawPl26, rawPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual inlined group-allocation prefix, including readonly stride load
and real metadata BL. The incoming argument registers are unrestricted. -/
theorem raw_slot_group_entry [RlpRawPlaced]
    (s : State) (sc : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hpc : s.pc = rawPl26.base + allocSlotOff_ag) (hrun : s.status = .Running)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl25.base) s
      (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ Frame)
      (fun sf P_f => sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ RawSlotPureStatePres s sf ∧ sf.mem = s.mem ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧ sf.readReg64 .x26 = Obj.pageOf (rawAllocatorAddrs rawMpl).sizeClasses ∧
        sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧ sf.readReg64 .lr = rawPl26.base + allocSlotOff_after_meta ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → r ≠ .x27 → r ≠ .x30 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf644 := raw_slot_add_644_fetch rawPl26.base (fun _ => none)
  dsimp only [allocSlotOff_ag, allocSlotOff_after_meta] at hpc ⊢
  obtain ⟨RestSc, hSplitSc⟩ := split_sizeClass_ro (rawAllocatorAddrs rawMpl).sizeClasses hsc Frame
  have hScAddr : (rawAllocatorAddrs rawMpl).sizeClasses + (BitVec.ofNat 64 sc <<< 1) = (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * sc) := by
    have : BitVec.ofNat 64 sc <<< 1 = BitVec.ofNat 64 (2 * sc) := by bv_omega
    rw [this]
  have ⟨hStr27, hStr24⟩ := ag_entry_strides hsc
  conv => arg 4; rw [hSplitSc, ← hScAddr]
  wp_steps
  conv => arg 4; rw [hScAddr, ← hSplitSc]
  refine SepWP.done (by simp [arm64_norm]) (by simp [hrun])
    ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
     by simpa using hStr24, by simp, by simpa using hStr27, by simp, fun r hr0 hr1 hr24 hr26 hr27 hr30 => ?_, rfl⟩
  simp only [State.readReg64_setPC, State.readReg64_writeReg64_ne _ _ _ _ hr30,
    State.readReg64_writeReg64_ne _ _ _ _ hr24, State.readReg64_writeReg64_ne _ _ _ _ hr27,
    State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr0,
    State.readReg64_writeReg64_ne _ _ _ _ hr26]


end CaseStudies.AlloyRlp.Proofs.Raw
