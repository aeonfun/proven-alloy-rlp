module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedZero
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_slot_add_1784_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1784#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1784, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c0#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_1792_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1792#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 26#5)
        ((lo12Of (rawPl26.ρ "__malloc_size_classes")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1792, kind := .addLo12, sym := "__malloc_size_classes"})
    (w := 0x91000343#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_1856_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1856#64) =
      some (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1856, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002d6#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_1920_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1920#64) =
      some (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5)
        ((lo12Of (rawPl26.ρ "__malloc_size_classes")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1920, kind := .addLo12, sym := "__malloc_size_classes"})
    (w := 0x9100035a#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl) rfl rfl

/-- Real nested return continuation: context/counter, parent descriptor
and readonly stride loads, including both root-parent stride cases. All
owned bytes, process, permissions and the physical budget are preserved. -/
theorem raw_slot_nested_enframe_load [RlpRawPlaced]
    (s : State) (mmapCnt : BitVec 32) (pSc pIdx : Nat) (pg : GroupDesc) (Frame : SepProp)
    (hpSc24 : pSc ≤ 24) (hpIdx31 : pIdx ≤ 31)
    (hpgSc : pg.sc = pSc) (hpgLast : pg.lastIdx ≤ 31) (hpgMap : pg.maplen < 2 ^ 52)
    (hpgNested : pg.maplen = 0 → 1 ≤ pg.lastIdx)
    (hpgMapBound : 0 < pg.maplen → pg.maplen * 4096 ≤ 2 ^ 48)
    (hpc : s.pc = rawPl26.base + allocSlotOff_after_self) (hrun : s.status = .Running)
    (hw0 : s.readReg32 .x0 = BitVec.ofNat 32 pIdx)
    (hw25 : s.readReg32 .x25 = BitVec.ofNat 32 pSc)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx26 : s.readReg64 .x26 = Obj.pageOf (rawAllocatorAddrs rawMpl).sizeClasses) :
    let Pre :=
      (((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ mmapCnt) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * pSc)) ↦₆₄ pg.metaPtr) ∗
      ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
      (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_enframe_hdr) s Pre
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        sf.readReg64 .x2 = BitVec.zeroExtend 64 mmapCnt ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4) ∧
        sf.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        sf.readReg64 .x6 = BitVec.ofNat 64 pg.stride ∧
        sf.readReg64 .x7 = pg.metaPtr ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x7 → r ≠ .x25 → r ≠ .x26 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = Pre)
      (fun _ => ⌜False⌝) := by
  intro Pre
  have hf1784 := raw_slot_add_1784_fetch rawPl26.base (fun _ => none)
  have hf1792 := raw_slot_add_1792_fetch rawPl26.base (fun _ => none)
  have hf1856 := raw_slot_add_1856_fetch rawPl26.base (fun _ => none)
  have hf1920 := raw_slot_add_1920_fetch rawPl26.base (fun _ => none)
  have hpSc48 : pSc < 48 := by omega
  have hpStrHi := slotStride_le_2336_of_le_24 hpSc24
  have hbit31 : (s.readReg64 (Reg.gpr 0#5)).getLsbD 31 = false :=
    pIdx_bit31_false hpIdx31 (s.readReg64 .x0) hw0
  have hsx25 := sbfm_sxtw_ofNat (by omega : pSc ≤ 65536) (s.readReg64 (Reg.gpr 25#5)) hw25
  have hActAddr := ctx_off_active (ctxAddr := (rawAllocatorAddrs rawMpl).ctx) hpSc48
  have hScAddr : (rawAllocatorAddrs rawMpl).sizeClasses + (BitVec.ofNat 64 pSc <<< 1) =
      (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * pSc) := by
    have : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) := by bv_omega
    rw [this]
  obtain ⟨RestSc, hSplitSc⟩ := split_sizeClass_ro (rawAllocatorAddrs rawMpl).sizeClasses hpSc48
    ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame)
  have hMetaSplit : ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) =
      ((pg.metaPtr ↦₆₄ pg.prev) ∗ ((pg.metaPtr + 8#64) ↦₆₄ pg.next) ∗
       ((pg.metaPtr + 16#64) ↦₆₄ pg.mem) ∗ ((pg.metaPtr + 24#64) ↦₃₂ pg.availMask) ∗
       ((pg.metaPtr + 28#64) ↦₃₂ pg.freedMask) ∗
       ((pg.metaPtr + 32#64) ↦₆₄ pg.packedWord) ∗ Frame) := by
    rw [GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
  have ⟨_, hb0_last⟩ := GroupDesc.packedWord_byte0 pg hpgLast
  have ⟨_, _, hpf_map, hpf_sc16⟩ :=
    GroupDesc.packedWord_fields pg hpgLast (by omega) hpgMap
  dsimp only [allocSlotOff_after_self, allocSlotOff_enframe_hdr] at hpc ⊢
  refine SepWP.seq (mid := rawPl26.base + (words_insn_off% blk08Words 0x540002c1#32))
    (Mid := fun s1 P1 =>
      (s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧
        s1.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        s1.readReg64 .x2 = BitVec.zeroExtend 64 mmapCnt ∧
        s1.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4) ∧
        s1.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        s1.readReg64 .x7 = pg.metaPtr ∧
        s1.readReg64 .x26 = Obj.pageOf (rawAllocatorAddrs rawMpl).sizeClasses ∧
        s1.pstate.z = decide (pg.lastIdx = 0) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 →
          r ≠ .x7 → r ≠ .x25 → s1.readReg64 r = s.readReg64 r)) ∧
      P1 = Pre) ?_ ?_
  · conv =>
      arg 4; dsimp only [Pre]
      rw [hSplitSc, hMetaSplit, split_m32_b0 pg.metaPtr pg.packedWord Frame]
    wp_sym_steps
    refine SepWP.done rfl (by simp [hrun])
      ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp; change BitVec.zeroExtend 64 (s.readReg32 .x0) = _
      rw [hw0]; exact zext32_ofNat_lt32 (by omega)
    · simp
    · rw [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_same _ _ _ (by decide) (by decide), sbfm_sxtw_eq]
      simp [w5_sub4_eq hpSc24]
      exact sxtw_ofNat_lt31 (by omega)
    · simp [State.readReg32, w5_sub4_eq hpSc24]
    · simp
    · simp [hx26]
    · simp
      have hb0_64 : BitVec.zeroExtend 64 (pg.packedWord.extractLsb' 0 8) &&& 31#64 =
          BitVec.ofNat 64 pg.lastIdx := by
        rw [zext64_mask31_eq_zext32, hb0_last]
        exact zext32_ofNat_lt32 (by omega)
      rw [hb0_64]
      by_cases h0 : pg.lastIdx = 0
      · rw [h0]; rfl
      · simp only [h0, decide_false, beq_eq_false_iff_ne]
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.lastIdx < 2 ^ 64)] at ht
        exact h0 ht
    · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr7 hr25
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr1,
        State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
        State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5,
        State.readReg64_writeReg64_ne _ _ _ _ hr7, State.readReg64_writeReg64_ne _ _ _ _ hr25]
    · dsimp only [Pre]
      rw [← split_m32_b0 pg.metaPtr pg.packedWord Frame, ← hMetaSplit]
      have hRew : ((((rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * pSc)) ↦₁₆ᵣ
            BitVec.ofNat 16 (sizeClass pSc)) ∗ RestSc ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) =
          (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) := by
        simpa only [sepConj_assoc] using hSplitSc.symm
      exact congrArg (_ ∗ ·) (congrArg (_ ∗ ·) hRew)
  · intro s1 P1 hpc1 hrun1
      ⟨⟨hsp1, hal1, hpsp1, hx1_1, hx2_1, hx3_1, hw5_1, hx7_1, hx26_1, hz1, hregs1⟩, hP1⟩
    subst hP1
    by_cases hLast0 : pg.lastIdx = 0
    · have hMapPos : 0 < pg.maplen :=
        Nat.pos_of_ne_zero fun hm0 => by have := hpgNested hm0; omega
      have hcond_ne : ConditionHolds CondCode.NE s1.pstate = false := by
        simp [ConditionHolds, hz1, hLast0]
      have htst_map : (pg.packedWord &&& 0xfffffffffffff000#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0
        have hsh := mask_f000_shr12 pg.packedWord
        rw [h0] at hsh
        have hm0 : BitVec.ofNat 64 pg.maplen = 0#64 := hpf_map.symm.trans hsh.symm
        have ht := congrArg BitVec.toNat hm0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.maplen < 2 ^ 64)] at ht
        change pg.maplen = 0 at ht
        omega
      have hStrEq : pg.stride = pg.maplen * 4096 - 16 := by
        simp [GroupDesc.stride, hLast0, hMapPos]
      conv => arg 4; dsimp only [Pre]; rw [hMetaSplit]
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simp [hrun1], hsp1, by simpa [State.spAligned] using hal1, hpsp1,
         by simp [hx1_1], by simp [hx2_1], by simp [hx3_1],
         by simp [State.readReg32]; exact hw5_1,
         ?_, by simp [hx7_1], ?_, ?_⟩
      · simp [hStrEq, maplen_stride_calc hpgLast (by omega) hpgMap hMapPos (hpgMapBound hMapPos)]
      · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr25 _
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr6]
        exact hregs1 r hr0 hr1 hr2 hr3 hr4 hr5 hr7 hr25
      · dsimp only [Pre]; rw [← hMetaSplit]
    · have hcond_ne : ConditionHolds CondCode.NE s1.pstate = true := by
        simp [ConditionHolds, hz1, hLast0]
      have hStrEq : pg.stride = slotStride pSc := by
        simp [GroupDesc.stride, hLast0, hpgSc]
      have hubfx : (BitVec.zeroExtend 64 (pg.packedWord.extractLsb' 0 16) >>> 6) &&& 63#64 =
          BitVec.ofNat 64 pSc := by
        rw [← hpgSc]; exact hpf_sc16
      conv =>
        arg 4; dsimp only [Pre]
        rw [hSplitSc, hMetaSplit, split_m32 pg.metaPtr pg.packedWord Frame]
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simp [hrun1], hsp1, by simpa [State.spAligned] using hal1, hpsp1,
         by simp [hx1_1], by simp [hx2_1], by simp [hx3_1],
         by simp [State.readReg32]; exact hw5_1,
         ?_, by simp [hx7_1], ?_, ?_⟩
      · simp [hStrEq]; exact ubfiz_stride_eq hpSc24
      · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr25 hr26
        simp only [State.readReg64_setPC,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr6,
          State.readReg64_writeReg64_ne _ _ _ _ hr26]
        exact hregs1 r hr0 hr1 hr2 hr3 hr4 hr5 hr7 hr25
      · dsimp only [Pre]
        rw [← split_m32 pg.metaPtr pg.packedWord Frame, ← hMetaSplit]
        have hRew : ((((rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * pSc)) ↦₁₆ᵣ
              BitVec.ofNat 16 (sizeClass pSc)) ∗ RestSc ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) =
            (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) := by
          simpa only [sepConj_assoc] using hSplitSc.symm
        exact congrArg (_ ∗ ·) (congrArg (_ ∗ ·) hRew)

end CaseStudies.AlloyRlp.Proofs.Raw
