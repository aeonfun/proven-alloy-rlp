module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotMmapCall
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_slot_add_1188_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1188#64) =
      some (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1188, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002d6#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- Actual group publication and original twelve-register stack epilogue.
All stores preserve exact permissions and the physical budget. -/
theorem raw_slot_publish_new_group_core [RlpRawPlaced]
    (s : State) (sp0 ret_pc m mb useOld m16 mb0 : BitVec 64)
    (m24 m28 : BitVec 32) (b8Old : BitVec 8)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 : BitVec 64)
    (sc activeIdx lastIdx maplen : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hLast31 : lastIdx ≤ 31) (hActLe : activeIdx ≤ lastIdx)
    (hpc : s.pc = rawPl26.base + allocSlotOff_pub_add)
    (hrun : s.status = .Running) (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx19 : s.readReg64 .x19 = m) (hx0 : s.readReg64 .x0 = mb)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 activeIdx)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 lastIdx)
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 (lastIdx + 1))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    let w64 := BitVec.ofNat 64 maplen <<< 12
    let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
    let packedW : BitVec 64 :=
      (((BitVec.ofNat 64 lastIdx &&& 0x1f#64) ||| (1#64 <<< 5)) |||
        ((BitVec.ofNat 64 sc &&& 0x3f#64) <<< 6) ||| w64)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) ret_pc s
      ((((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗
       (((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
       (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ m16) ∗
       ((m + 24#64) ↦₃₂ m24) ∗ ((m + 28#64) ↦₃₂ m28) ∗
       ((m + 32#64) ↦₁₆ w64.extractLsb' 0 16) ∗
       ((m + 34#64) ↦₁₆ w64.extractLsb' 16 16) ∗
       ((m + 36#64) ↦₃₂ w64.extractLsb' 32 32) ∗
       (mb ↦₆₄ mb0) ∗ ((mb + 8#64) ↦₈ b8Old) ∗
       ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
       ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
       ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
       ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
       ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
       ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = sp0 ∧ sf.spAligned = true ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .x30 = ret_pc ∧
        ∃ actB : BitVec 8, (actB &&& 0x1f#8).toNat = activeIdx ∧
          P_f = ((((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗
            (((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄
              (useOld + BitVec.ofNat 64 (lastIdx + 1))) ∗
            (m ↦₆₄ m) ∗ ((m + 8#64) ↦₆₄ m) ∗ ((m + 16#64) ↦₆₄ mb) ∗
            ((m + 24#64) ↦₃₂ (initAvail - 1#32)) ∗
            ((m + 28#64) ↦₃₂ ((2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail)) ∗
            ((m + 32#64) ↦₆₄ packedW) ∗
            (mb ↦₆₄ m) ∗ ((mb + 8#64) ↦₈ actB) ∗
            ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
            ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
            ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
            ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
            ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
            ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf1188 := raw_slot_add_1188_fetch rawPl26.base (fun _ => none)
  intro w64 initAvail packedW
  dsimp only [allocSlotOff_pub_add] at hpc
  have hoff_u := ctx_off_usage (ctxAddr := (rawAllocatorAddrs rawMpl).ctx) hsc
  have hoff_a := ctx_off_active (ctxAddr := (rawAllocatorAddrs rawMpl).ctx) hsc
  have hAl0 := spAligned_of_sub96 hsp hsAl
  iterate 10 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str32_cl m2 hm2 hcl1 hcl2
  wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  iterate 4 wp_step
  wp_str32_cl m4 hm4 hcl3 hcl4
  wp_str64_cl m5 hm5 hcl4 hcl5
  iterate 3 wp_step
  wp_str8_cl m6 hm6 hcl5 hcl6
  iterate 6 wp_step
  wp_str32_cl m7 hm7 hcl6 hcl7
  wp_str16_cl m8 hm8 hcl7 hcl8
  iterate 6 wp_step
  wp_stp64_cl m9 hm9 hcl8 hcl9
  wp_step
  wp_str64_cl m10 hm10 hcl9 hcl10
  wp_steps
  have hperm := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans
    (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))
  have hAct31 : activeIdx ≤ 31 := Nat.le_trans hActLe hLast31
  have hav := pub_avail_eq hAct31
  have hlsh := pub_avail_eq hLast31
  refine SepWP.done rfl ?_ ?_
  · simp [hrun]
  · refine ⟨by simp [hrun], by simp, by simpa [State.spAligned] using hAl0, (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
      by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp,
      _, pub_actB_mask b8Old _ rfl hAct31, ?_⟩
    dsimp only [w64, initAvail, packedW]
    rw [hav, hlsh]
    refine congrArg (_ ∗ ·) (congrArg (_ ∗ ·) (congrArg (_ ∗ ·) (congrArg (_ ∗ ·)
      (congrArg (_ ∗ ·) (congrArg (_ ∗ ·) (congrArg (_ ∗ ·) ?_))))))
    exact fold_m32_pub m lastIdx sc maplen _ _ rfl rfl _

theorem raw_slot_publish_new_group [RlpRawPlaced]
    {s : State}
    (sp0 ret_pc m mb useOld m16 mb0 : BitVec 64)
    (m24 m28 : BitVec 32) (b8Old : BitVec 8)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 : BitVec 64)
    (sc activeIdx lastIdx maplen : Nat)
    (pm : Option (BitVec 64)) (ncap : Nat) (fzero : Bool)
    (Frame : SepProp) (oom : State → SepProp)
    (hsc : sc < 48) (hLast31 : lastIdx ≤ 31) (hActLe : activeIdx ≤ lastIdx)
    (hpc : s.pc = rawPl26.base + allocSlotOff_pub_add)
    (hrun : s.status = .Running) (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx19 : s.readReg64 .x19 = m) (hx0 : s.readReg64 .x0 = mb)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 activeIdx)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 lastIdx)
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 (lastIdx + 1))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) ret_pc s
      ((((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗
       (((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
       (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ m16) ∗
       ((m + 24#64) ↦₃₂ m24) ∗ ((m + 28#64) ↦₃₂ m28) ∗
       ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12)) ∗
       (mb ↦₆₄ mb0) ∗ ((mb + 8#64) ↦₈ b8Old) ∗
       ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
       ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
       ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
       ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
       ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
       ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = sp0 ∧ sf.spAligned = true ∧
        RawSlotPureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧
        sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .x30 = ret_pc ∧
        ∃ actB : BitVec 8, (actB &&& 0x1f#8).toNat = activeIdx ∧
          let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
          let cg : GroupDesc := {
            metaPtr := m, prev := m, next := m, mem := mb,
            availMask := initAvail - 1#32,
            freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail,
            lastIdx := lastIdx, sc := sc, maplen := maplen, activeByte := actB,
            parentMeta := pm, nestedCap := ncap,
            slots := newGroupSlots lastIdx activeIdx, freshZero := fzero }
          P_f = ((((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗
            (((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄
              (useOld + BitVec.ofNat 64 (lastIdx + 1))) ∗
            (m ↦ₛ cg.metaBytes) ∗ (mb ↦₆₄ m) ∗ ((mb + 8#64) ↦₈ actB) ∗
            ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
            ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
            ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
            ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
            ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
            ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame))
      oom := by
  conv =>
    arg 4
    simp only [sepConj_assoc]
    rw [split_m32 m (BitVec.ofNat 64 maplen <<< 12)]
  refine SepWP.mono (raw_slot_publish_new_group_core s sp0 ret_pc m mb useOld m16 mb0 m24 m28 b8Old
    r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 sc activeIdx lastIdx maplen Frame
    hsc hLast31 hActLe hpc hrun hsp hsAl
    hx22 hx23 hx21 hx19 hx0 hx1 hx2 hx28 hcl) ?_
    (oom' := oom) (by intro sf R _ hm; simp at hm)
  intro sf P_f _ _ hpost
  rcases hpost with ⟨h1, h2, h3, hpsp, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, actB, hActB, hPf⟩
  refine ⟨h1, h2, h3, hpsp, hpsp.2.2, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, actB, hActB, ?_⟩
  dsimp only
  rw [GroupDesc.metaBytes_pointsTo m]
  simpa only [GroupDesc.packedWord, sepConj_assoc] using hPf


end CaseStudies.AlloyRlp.Proofs.Raw
