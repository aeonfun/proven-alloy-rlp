module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSlotCall
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotEntryMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotEntry 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [0 → 44]
gen_placed_odd_sites tierCSlotEntryPC26 tierCSlotEntryLib26 tierCSlotEntryTree26
  tierCSlotEntry26_code_eq tierCSlotEntry26_tree_size
  via_placement tierCSlotEntryPl26 tierCSlotEntryPlaceable26 [20 → 20]

@[simp, arm64_norm, wp_norm] theorem tierCSlotEntry_context [RlpTierCHeapPlaced] :
    tierCSlotEntryPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotEntryPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCSlotEntryPC26_rebase_fetch_0x18 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotEntryPC26.rebase b X).fetch (b + 24#64) =
      some (.addSubImm .W64 .ADD .x3 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c3#32) (r :=
    { off := 24, kind := .addLo12, sym := "__malloc_context" }) tierCSlotEntryPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotEntry26_code_eq tierCSlotEntry26_tree_size tierCSlotEntryPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotEntry_context] using
      (blk_target_ext_zero (lib := tierCSlotEntryLib26) (pl := tierCSlotEntryPl26)
        (r := { off := 24, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

abbrev tierCSlotSaved8 (sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 : BitVec 64) : SepProp :=
  ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
  ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
  ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
  ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26)

/-- Actual alloc_slot prologue, four saved-register pairs and class-indexed
active-head load. High bits of the incoming class register are unrestricted;
the W32 argument and all physical/permission/process facts are exact. -/
theorem tierCAllocatorVm_slot_entry [RlpTierCHeapPlaced]
    (s0 : State) (sc req : Nat) (ctxBs : List (BitVec 8)) (active : BitVec 64)
    (u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hsc : sc < 48) (hCtxLen : ctxBs.length = 928)
    (hActive : ByteSlice.readLE ctxBs (80 + 8 * sc) 8 = active)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (tierCSlotEntryPl26.base + 48#64) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs))
      (sepPost (fun sf => sf.sp = s0.sp - 96#64 ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (sc + 10) ∧
        sf.readReg64 .x2 = active ∧ sf.readReg64 .x3 = tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = BitVec.ofNat 64 req ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs s0)
        (tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
          (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
          (s0.readReg64 .x25) (s0.readReg64 .x26) ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs))) := by
  have hSx := sbfm_sxtw_sc_of_lt48 hsc h0
  have hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 req := by rw [← h1]; simp
  have hScAdd : BitVec.ofNat 64 sc + 10#64 = BitVec.ofNat 64 (sc + 10) := by bv_omega
  have hAddr : BitVec.ofNat 64 (sc + 10) <<< 3 = BitVec.ofNat 64 (80 + 8 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.add_comm]
  have hsp0 : s0.sp &&& 15#64 = 0#64 := by simpa only [State.spAligned, beq_iff_eq] using hsp
  have hsp1 : ((s0.sp - 96#64) &&& 15#64 == 0#64) = true := spAligned_sub96 hsp
  simp only [tierCSlotSaved8, sepConj_assoc]
  wp_stp64_perm m1 hm1
  wp_step
  wp_stp64_perm m2 hm2
  wp_step
  wp_stp64_perm m3 hm3
  wp_steps 3
  wp_stp64_perm m4 hm4
  wp_steps
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨⟨rfl, rfl, hm4.trans (hm3.trans (hm2.trans hm1)), rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by simp only [arm64_norm], ?_, ?_, by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [arm64_norm], ?_, by simp only [arm64_norm],
      ?_, by simp only [arm64_norm], by simpa only [arm64_norm] using hx1,
      by simp only [arm64_norm], by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [calleeSavedVRegs, arm64_norm]⟩, Entails.refl _⟩
    · simp only [arm64_norm, hSx, hScAdd]
    · simpa only [arm64_norm, hSx, hScAdd, hAddr] using hActive
    · simpa only [arm64_norm] using hSx
    · simpa only [arm64_norm] using hSx

end CaseStudies.AlloyRlp.Proofs
