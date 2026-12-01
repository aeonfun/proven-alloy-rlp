module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNullRoot
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage5

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

gen_placed_odd_sites rawPC26 rawLib26 rawTree26 raw26_code_eq raw26_tree_size
  via_placement rawPl26 rawPlaceable26 [1664 → 1664]

@[simp, arm64_norm] theorem raw_slot_add_1672_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1672#64) =
      some (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5)
        ((lo12Of (rawPl26.ρ "debruijn32.4681 [musl_heap]")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1672, kind := .addLo12, sym := "debruijn32.4681 [musl_heap]"})
    (w := 0x91000084#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "debruijn32.4681 [musl_heap]") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_1680_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1680#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 26#5)
        ((lo12Of (rawPl26.ρ "__malloc_size_classes")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1680, kind := .addLo12, sym := "__malloc_size_classes"})
    (w := 0x91000343#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl) rfl rfl

/-- Actual nested entry, parent size-class calculation, readonly table
loads and recursive BL. The parent class/request are computed from the real
count/stride, with exact physical/permission and caller-frame preservation. -/
theorem raw_slot_nested_call_prep [RlpRawPlaced]
    (s : State) (sc cnt' : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hv : ValidNestedCnt sc cnt')
    (hpc : s.pc = rawPl26.base + allocSlotOff_nested) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx26 : s.readReg64 .x26 = Obj.pageOf (rawAllocatorAddrs rawMpl).sizeClasses) :
    let u := cnt' * sizeClass sc
    let pSc := sizeToClassUnits u
    let needed := cnt' * slotStride sc + 12
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base) s
      (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
       ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg32 .x0 = BitVec.ofNat 32 pSc ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 needed ∧
        sf.readReg32 .x25 = BitVec.ofNat 32 pSc ∧
        sf.readReg64 .lr = rawPl26.base + allocSlotOff_after_self ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x25 → r ≠ .x30 → sf.readReg64 r = s.readReg64 r) ∧
        (P_f ⊢ ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
          ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro u pSc needed
  have hf1672 := raw_slot_add_1672_fetch rawPl26.base (fun _ => none)
  have hf1680 := raw_slot_add_1680_fetch rawPl26.base (fun _ => none)
  have ⟨hmul, hu_lo, hu_hi⟩ := nested_u_bounds hsc hv
  have hx0_u : s.readReg64 .x0 = BitVec.ofNat 64 (16 * (cnt' * sizeClass sc)) := by rw [hx0, hmul]
  have hx25_u :
      BitVec.ofNat 64 (16 * (cnt' * sizeClass sc)) >>> 4 = BitVec.ofNat 64 (cnt' * sizeClass sc) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * (cnt' * sizeClass sc) < 2 ^ 64),
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cnt' * sizeClass sc < 2 ^ 64)]
    omega
  dsimp only [allocSlotOff_nested, allocSlotOff_after_self] at hpc ⊢
  by_cases hu9 : u ≤ 9
  · have hbr : (BitVec.ofNat 64 (16 * (cnt' * sizeClass sc))).ule 144#64 = true := by
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (cnt' * sizeClass sc) < 2 ^ 64)]
      change 16 * (cnt' * sizeClass sc) ≤ 144; omega
    have hpSc_eq : pSc = cnt' * sizeClass sc := by simp [pSc, sizeToClassUnits, hu9, u]
    wp_sym_steps
    refine SepWP.done (by simp [arm64_norm]) (by simp [hrun])
      ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), ?_, ?_, ?_,
       by simp [arm64_norm], ?_, by sep_entail⟩
    · simp [State.readReg32, hpSc_eq]
    · simp [needed, hmul]; bv_omega
    · simp [State.readReg32, hpSc_eq]
    · intro r hr0 hr1 _ _ _ _ _ hr25 hr30
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr30,
        State.readReg64_writeReg64_ne _ _ _ _ hr0,
        State.readReg64_writeReg64_ne _ _ _ _ hr25,
        State.readReg64_writeReg64_ne _ _ _ _ hr1]
  · have hu10 : 10 ≤ cnt' * sizeClass sc := by omega
    have hbr : (BitVec.ofNat 64 (16 * (cnt' * sizeClass sc))).ule 144#64 = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (cnt' * sizeClass sc) < 2 ^ 64)]
      change ¬ (16 * (cnt' * sizeClass sc) ≤ 144); omega
    obtain ⟨hidx_lt, hbaseMid_lt, hsc1_lt, _hpSc_lt, _hidxBv, hidx64, hmidOff, hsc1Off, hwSc2⟩ :=
      nested_sizeToClass_bv hu10 hu_hi
    have hx0_add1 : BitVec.ofNat 64 (cnt' * sizeClass sc) + 1#64 =
        BitVec.ofNat 64 (cnt' * sizeClass sc + 1) :=
      (BitVec.ofNat_add (cnt' * sizeClass sc) 1).symm
    have hneed_add : BitVec.ofNat 64 (16 * (cnt' * sizeClass sc)) + 12#64 =
        BitVec.ofNat 64 needed := by
      simp only [needed, hmul]; exact (BitVec.ofNat_add (16 * (cnt' * sizeClass sc)) 12).symm
    let idx := sizeToClassHashIdx (cnt' * sizeClass sc)
    let b8 := debruijn32Table.getD idx 0#8
    let baseSc := (b8.toNat - 1) * 4
    let sc1 := if cnt' * sizeClass sc + 1 > sizeClass (baseSc + 1) then baseSc + 2 else baseSc
    refine SepWP.join_same (pc_join := rawPl26.base + (words_insn_off% blk08Words 0x38624899#32))
      (fun s1 => s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧
        s1.readReg64 .x0 = BitVec.ofNat 64 (cnt' * sizeClass sc + 1) ∧
        s1.readReg64 .x1 = BitVec.ofNat 64 needed ∧
        s1.readReg64 .x2 = BitVec.ofNat 64 idx ∧
        s1.readReg64 .x3 = (rawAllocatorAddrs rawMpl).sizeClasses ∧
        s1.readReg64 .x4 = (rawAllocatorAddrs rawMpl).debruijnFree ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x25 → s1.readReg64 r = s.readReg64 r)) ?_ ?_
    · wp_sym_steps
      refine SepWP.done (by simp [arm64_norm]) (by simp [hrun])
        ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), ?_, ?_, ?_, ?_, ?_, ?_⟩, by sep_entail⟩
      · simp [hx0_add1]
      · simp
      · refine Eq.trans ?_ hidx64
        simp [hx0_add1, lsr32_2, lsr32_27]
      · simp
      · simp
      · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr1,
          State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
          State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5,
          State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr25]
    · intro s1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hs1_0, hs1_1, hs1_2, hs1_3, hs1_4, hs1_regs⟩
      have hidx_zext := zext32_ofNat_lt32 hidx_lt
      have hDbAddr : (rawAllocatorAddrs rawMpl).debruijnFree + BitVec.ofNat 64 idx =
          (rawAllocatorAddrs rawMpl).debruijnFree + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) := by
        change _ = (rawAllocatorAddrs rawMpl).debruijnFree + BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 idx))
        rw [hidx_zext]
      have hMidAddr : (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * (baseSc + 1)) =
          (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.signExtend 64
            (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.zeroExtend 32 b8 - 1#32) <<< 2) + 1#32) <<< 1 := by
        rw [lsl32_2, hmidOff]
      simp only [lsl32_2, BitVec.zeroExtend_eq_setWidth] at hMidAddr
      obtain ⟨RestDb, hSplitDb⟩ := split_debruijn_ro (rawAllocatorAddrs rawMpl).debruijnFree hidx_lt Frame
      obtain ⟨RestScMid, hSplitScMid⟩ := split_sizeClass_ro (rawAllocatorAddrs rawMpl).sizeClasses hbaseMid_lt
        ((((rawAllocatorAddrs rawMpl).debruijnFree + BitVec.ofNat 64 idx) ↦₈ᵣ b8) ∗ RestDb ∗ Frame)
      conv =>
        arg 4
        rw [hSplitDb, hSplitScMid, hDbAddr, hMidAddr]
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_nested_sc1)
        (Mid := fun sm Pm =>
          (sm.sp = s.sp ∧ sm.spAligned = s.spAligned ∧ RawSlotPureStatePres s sm ∧
            sm.readReg64 .x0 = BitVec.ofNat 64 (cnt' * sizeClass sc + 1) ∧
            sm.readReg64 .x1 = BitVec.ofNat 64 needed ∧
            sm.readReg64 .x2 = (rawAllocatorAddrs rawMpl).sizeClasses ∧
            sm.readReg32 .x25 =
              (let wBase := (BitVec.zeroExtend 32 b8 - 1#32) <<< 2
               if (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass (baseSc + 1)))).ult
                    (BitVec.ofNat 64 (cnt' * sizeClass sc + 1))
               then wBase + 2#32 else wBase) ∧
            (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
              r ≠ .x25 → sm.readReg64 r = s.readReg64 r)) ∧
          Pm = (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
            ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ Frame)) ?_ ?_
      · dsimp only [allocSlotOff_nested_sc1]
        wp_sym_steps
        conv => arg 4; rw [← hMidAddr, ← hDbAddr]
        refine SepWP.done rfl (by simp [hrun1])
          ⟨⟨by simp [hsp1], by simpa [State.spAligned] using hal1, hpsp1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [hs1_0]
        · simp [hs1_1]
        · simp
        · simp [State.readReg32]; rfl
        · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
            State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5,
            State.readReg64_writeReg64_ne _ _ _ _ hr25]
          exact hs1_regs r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
        · simpa only [sepConj_assoc] using (hSplitScMid.symm.trans (by rw [← hSplitDb]))
      · intro sm Pm hpcm hrunm ⟨⟨hspm, halm, hpspm, hm0, hm1, hm2, hm25, hmregs⟩, hPm⟩
        subst hPm
        have hSc1Addr : (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * sc1) =
            (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.signExtend 64 (BitVec.setWidth 32 (sm.readReg64 .x25)) <<< 1 := by
          change _ = (rawAllocatorAddrs rawMpl).sizeClasses + BitVec.signExtend 64 (sm.readReg32 .x25) <<< 1
          rw [hm25, hsc1Off]
        obtain ⟨RestSc1, hSplitSc1⟩ := split_sizeClass_ro (rawAllocatorAddrs rawMpl).sizeClasses hsc1_lt
          (((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ Frame)
        conv => arg 4; rw [hSplitSc1, hSc1Addr]
        dsimp only [allocSlotOff_nested_sc1] at hpcm
        wp_sym_steps
        conv => arg 4; rw [← hSc1Addr]
        refine SepWP.done (by simp [arm64_norm]) (by simp [hrunm])
          ⟨by simp [hrunm], hspm, by simpa [State.spAligned] using halm, hpspm,
           ?_, ?_, ?_, by simp [arm64_norm], ?_, ?_⟩
        · change BitVec.setWidth 32
              (if (BitVec.ofNat 64 (cnt' * sizeClass sc + 1)).ule
                    (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc1))) = true
               then BitVec.setWidth 64 (sm.readReg32 .x25)
               else BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (sm.readReg32 .x25) + 1#64))) =
              BitVec.ofNat 32 pSc
          rw [cinc_hi_eq, hm25]; exact hwSc2
        · simp [hm1]
        · change BitVec.setWidth 32
              (if (BitVec.ofNat 64 (cnt' * sizeClass sc + 1)).ule
                    (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc1))) = true
               then BitVec.setWidth 64 (sm.readReg32 .x25)
               else BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (sm.readReg32 .x25) + 1#64))) =
              BitVec.ofNat 32 pSc
          rw [cinc_hi_eq, hm25]; exact hwSc2
        · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25 hr30
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr30, State.readReg64_writeReg64_ne _ _ _ _ hr0,
            State.readReg64_writeReg64_ne _ _ _ _ hr25, State.readReg64_writeReg64_ne _ _ _ _ hr2]
          exact hmregs r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
        · have hRew : ((((rawAllocatorAddrs rawMpl).sizeClasses + BitVec.ofNat 64 (2 * sc1)) ↦₁₆ᵣ
                BitVec.ofNat 16 (sizeClass sc1)) ∗ RestSc1 ∗
              ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ Frame) =
              (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
                ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ Frame) := by
            simpa only [sepConj_assoc] using hSplitSc1.symm
          rw [hRew]; sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
