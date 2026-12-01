module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotCountLoops
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

gen_placed_odd_sites rawPC26 rawLib26 rawTree26 raw26_code_eq raw26_tree_size
  via_placement rawPl26 rawPlaceable26 [680 → 680]

@[simp, arm64_norm] theorem raw_slot_add_672_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 672#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 672, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c0#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_libc_688_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 688#64) =
      some (.ldr .W64 .X64 false (.gpr 4#5)
        (.Offset (.gpr 2#5) (lo12Of (rawPl26.ρ "__libc" + 48#64)))) := by
  exact PlacedLib.fetch_rebase_ldstLo12_of_placeable
    (r := {off := 688, kind := .ldst64Lo12, sym := "__libc", addend := 48})
    (w := 0xf9400044#32) (scale := 3) rawPlaceable26 (by rfl_kernel) rfl
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl rfl rfl
    (by rfl_kernel) rfl

@[simp, arm64_norm, wp_norm] theorem raw_slot_libc_addr [RlpRawPlaced] :
    rawPl26.ρ "__libc" = (rawAllocatorAddrs rawMpl).libc := raw_meta_libc_addr

@[simp, arm64_norm, wp_norm] theorem raw_slot_med_cnt_addr [RlpRawPlaced] :
    rawPl26.ρ "med_cnt_tab [musl_heap]" = (rawAllocatorAddrs rawMpl).medCntTab := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "med_cnt_tab [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl,
    heapMallocngAddrs, mallocngAddrsOfPlacement]

@[simp, arm64_norm, wp_norm] theorem raw_slot_small_cnt_addr [RlpRawPlaced] :
    rawPl26.ρ "small_cnt_tab [musl_heap]" = (rawAllocatorAddrs rawMpl).smallCntTab := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "small_cnt_tab [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl,
    heapMallocngAddrs, mallocngAddrsOfPlacement]

theorem raw_slot_group_count [RlpRawPlaced]
    (s : State) (m useOld : BitVec 64) (sc : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hmNe0 : m ≠ 0#64)
    (hpc : s.pc = rawPl26.base + allocSlotOff_after_meta) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = m)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    let Pre :=
      (((rawAllocatorAddrs rawMpl).libc + 48#64) ↦₆₄ 4096#64) ∗
      (((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
      ((rawAllocatorAddrs rawMpl).medCntTab ↦ᵣ medCntTabBytes) ∗
      ((rawAllocatorAddrs rawMpl).smallCntTab ↦ᵣ smallCntTabBytes) ∗ Frame
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_cnt_join) s Pre
      (fun sf P_f => ∃ cnt, 1 ≤ cnt ∧ cnt ≤ 32 ∧
        cnt * slotStride sc ≤ 1048575 ∧
        (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) ∧
        (sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat) ∧
        (cnt = 1 → 9 ≤ sc) ∧
        cnt = Cost.cntRaw sc useOld.toNat ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x19 = m ∧ sf.readReg64 .x2 = useOld ∧ sf.readReg64 .x4 = 4096#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Pre)
      (fun _ => ⌜False⌝) := by
  have hf672 := raw_slot_add_672_fetch rawPl26.base (fun _ => none)
  have hf688 := raw_slot_libc_688_fetch rawPl26.base (fun _ => none)
  intro Pre
  dsimp only [allocSlotOff_after_meta, allocSlotOff_cnt_join] at hpc ⊢
  conv => arg 4; dsimp only [Pre]
  have hm0 : (m == 0#64) = false := beq_false_of_ne hmNe0
  have hoff_u := ctx_off_usage (ctxAddr := (rawAllocatorAddrs rawMpl).ctx) hsc
  have ⟨hslo, hshi⟩ := slotStride_bounds_48 hsc
  wp_sym_steps
  wp_if hgt8
  · have hsc9 : 9 ≤ sc := (cmp_sc8_slt hsc).mp hgt8
    have ⟨hmed_lo, hmed_hi, hmed_25⟩ := medCnt_entry_bounds hsc9 hsc
    obtain ⟨RestM, hsp_med⟩ := split_medCnt_ro (rawAllocatorAddrs rawMpl).medCntTab hsc
      (((rawAllocatorAddrs rawMpl).smallCntTab ↦ᵣ smallCntTabBytes) ∗ Frame)
    have hmad := med_cnt_addr_eq (rawAllocatorAddrs rawMpl).medCntTab hsc
    refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_cnt1)
      (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
        sj.readReg64 .x19 = m ∧ sj.readReg64 .x2 = useOld ∧ sj.readReg64 .x4 = 4096#64 ∧
        sj.readReg64 .x20 = BitVec.ofNat 64 (medCntTabBytes.getD (sc % 4) 0#8).toNat ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sj.readReg64 r = s.readReg64 r)) ?_ ?_
    · dsimp only [allocSlotOff_cnt1]
      conv => arg 4; simp only [sepConj_assoc]; rw [hsp_med]
      wp_sym_steps
      conv => arg 4; rw [← hsp_med]
      refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
        by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat], ?_⟩, by sep_entail⟩
      intro r hr0 hr1 hr2 hr4 hr19 hr20
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr20, State.readReg64_writeReg64_ne _ _ _ _ hr19,
        State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr2,
        State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr0]
    · intro sj1 hj1pc hj1run ⟨hsp1, hal1, hpsp1, h19_1, h2_1, h4_1, h20_1, hr1⟩
      change SepWP _ (rawPl26.base + allocSlotOff_cnt_join) sj1 Pre _ _
      have hl1 := raw_slot_count_loop1
        (medCntTabBytes.getD (sc % 4) 0#8).toNat sj1 useOld Pre
        (by omega) hmed_hi hj1pc hj1run h20_1 h2_1
      refine SepWP.seq hl1 ?_
      intro sj2 P2 hj2pc hj2run ⟨cnt1, hc1lo, hc1hi, hhalf1, _, hsp2, hal2, hpsp2, h1_2, h20_2, hr2, hP2⟩
      subst hP2
      have h27_2 : sj2.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) := by
        rw [hr2 .x27 (by decide) (by decide) (by decide),
          hr1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx27]
      have hl2 := raw_slot_count_loop2 cnt1 sj2 (slotStride sc) Pre
        hc1lo (by omega) hslo hshi hj2pc hj2run h20_2 h27_2 h1_2
      dsimp only [allocSlotOff_cnt_join] at hl2
      refine SepWP.mono hl2 ?_
      intro sf P_f _ _ ⟨cnt2, hc2lo, hc2hi, hprod, hhalf2, hsfrun, hsp3, hal3, hpsp3, h20_3, hr3, hPf⟩
      have hraw : cnt2 = Cost.cntRaw sc useOld.toNat := by
        rw [hhalf2 8 (by omega), hhalf1 8 (by omega)]
        simp only [Cost.cntRaw, Cost.medCnt, show ¬ sc < 9 by omega, ↓reduceIte]
      have hreg : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r := fun r h0 h1 h2 _ h4 h19 h20 =>
        (hr3 r h0 h20).trans ((hr2 r h0 h1 h20).trans (hr1 r h0 h1 h2 h4 h19 h20))
      refine ⟨cnt2, hc2lo, by omega, hprod, fun h25 => ?_, fun hle8 => by omega,
        fun _ => hsc9, hraw, hsfrun, hsp3.trans (hsp2.trans hsp1), hal3.trans (hal2.trans hal1),
        (hpsp1.trans hpsp2).trans hpsp3,
        by rw [hr3 .x19 (by decide) (by decide), hr2 .x19 (by decide) (by decide) (by decide), h19_1],
        by rw [hr3 .x2 (by decide) (by decide), hr2 .x2 (by decide) (by decide) (by decide), h2_1],
        by rw [hr3 .x4 (by decide) (by decide), hr2 .x4 (by decide) (by decide) (by decide), h4_1],
        h20_3,
        by rw [hreg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx21],
        by rw [hreg .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx23],
        by rw [hreg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx22],
        by rw [hreg .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx24],
        by rw [hr3 .x27 (by decide) (by decide), h27_2],
        hreg, hPf⟩
      have hmul : cnt2 * slotStride sc ≤ (medCntTabBytes.getD (sc % 4) 0#8).toNat * slotStride sc :=
        Nat.mul_le_mul_right _ (by omega)
      have := hmed_25 h25; omega
  · have hsc8 : sc ≤ 8 := by have := mt (cmp_sc8_slt hsc).mpr hgt8; omega
    obtain ⟨RestS, hsp_sm⟩ := split_smallCnt_ro (rawAllocatorAddrs rawMpl).smallCntTab hsc8 Frame
    have hsad := small_cnt_addr_eq (rawAllocatorAddrs rawMpl).smallCntTab hsc8
    conv => arg 4; simp only [sepConj_assoc]; rw [hsp_sm, ← hsad]
    wp_sym_steps
    wp_if hb0
    · conv => arg 4; rw [hsad, ← hsp_sm]
      have ⟨hc_lo, hc_hi, hc_bd⟩ := smallCnt_entry_bounds hsc8 (j := 0) (by omega)
      simp only [Nat.add_zero] at hc_lo hc_hi hc_bd
      have hraw : (smallCntTabBytes.getD (3 * sc) 0#8).toNat = Cost.cntRaw sc useOld.toNat := by
        have h0 := (zext8_shl2_ule_iff _ useOld).mp hb0
        simp only [Cost.cntRaw, Cost.smallCnt, Nat.add_zero, show sc < 9 by omega, h0, ↓reduceIte]
      refine SepWP.done rfl (by simp [hrun]) ⟨(smallCntTabBytes.getD (3 * sc) 0#8).toNat,
        by omega, by omega, by omega, fun _ => by omega,
        fun _ => ⟨0, by omega, by simp⟩, fun hc1 => by omega, hraw,
        by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
        by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat],
        by simpa using hx21, by simpa using hx23, by simpa using hx22,
        by simpa using hx24, by simpa using hx27, ?_, by simp only [Pre]⟩
      intro r h0 h1 h2 h3 h4 h19 h20
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h19,
        State.readReg64_writeReg64_ne _ _ _ _ h4, State.readReg64_writeReg64_ne _ _ _ _ h3,
        State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
        State.readReg64_writeReg64_ne _ _ _ _ h0]
    · wp_sym_steps
      wp_if hb1
      · conv => arg 4; rw [hsad, ← hsp_sm]
        have ⟨hc_lo, hc_hi, hc_bd⟩ := smallCnt_entry_bounds hsc8 (j := 1) (by omega)
        have hraw : (smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat = Cost.cntRaw sc useOld.toNat := by
          have h0 := mt (zext8_shl2_ule_iff _ useOld).mpr hb0
          have h1 := (zext8_shl2_ule_iff _ useOld).mp hb1
          simp only [Cost.cntRaw, Cost.smallCnt, Nat.add_zero, show sc < 9 by omega, h0, h1,
            ↓reduceIte]
        refine SepWP.done rfl (by simp [hrun]) ⟨(smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat,
          by omega, by omega, by omega, fun _ => by omega,
          fun _ => ⟨1, by omega, rfl⟩, fun hc1 => by omega, hraw,
          by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat],
          by simpa using hx21, by simpa using hx23, by simpa using hx22,
          by simpa using hx24, by simpa using hx27, ?_, by simp only [Pre]⟩
        intro r h0 h1 h2 h3 h4 h19 h20
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h19,
          State.readReg64_writeReg64_ne _ _ _ _ h4, State.readReg64_writeReg64_ne _ _ _ _ h3,
          State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
          State.readReg64_writeReg64_ne _ _ _ _ h0]
      · wp_sym_steps
        conv => arg 4; rw [hsad, ← hsp_sm]
        have ⟨hc_lo, hc_hi, hc_bd⟩ := smallCnt_entry_bounds hsc8 (j := 2) (by omega)
        have hraw : (smallCntTabBytes.getD (3 * sc + 2) 0#8).toNat = Cost.cntRaw sc useOld.toNat := by
          have h0 := mt (zext8_shl2_ule_iff _ useOld).mpr hb0
          have h1 := mt (zext8_shl2_ule_iff _ useOld).mpr hb1
          simp only [Cost.cntRaw, Cost.smallCnt, Nat.add_zero, show sc < 9 by omega, h0, h1,
            ↓reduceIte]
        refine SepWP.done rfl (by simp [hrun]) ⟨(smallCntTabBytes.getD (3 * sc + 2) 0#8).toNat,
          by omega, by omega, by omega, fun _ => by omega,
          fun _ => ⟨2, by omega, rfl⟩, fun hc1 => by omega, hraw,
          by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat],
          by simpa using hx21, by simpa using hx23, by simpa using hx22,
          by simpa using hx24, by simpa using hx27, ?_, by simp only [Pre]⟩
        intro r h0 h1 h2 h3 h4 h19 h20
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h19,
          State.readReg64_writeReg64_ne _ _ _ _ h4, State.readReg64_writeReg64_ne _ _ _ _ h3,
          State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
          State.readReg64_writeReg64_ne _ _ _ _ h0]


end CaseStudies.AlloyRlp.Proofs.Raw
