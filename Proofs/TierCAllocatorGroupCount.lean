module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountLoops
import VerifiedLibraries.Mallocng.Proofs.Cost.RootLen

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupSelectMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupSelect 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [664 → 816]
gen_placed_odd_sites tierCGroupSelectPC26 tierCGroupSelectLib26 tierCGroupSelectTree26
  tierCGroupSelect26_code_eq tierCGroupSelect26_tree_size
  via_placement tierCGroupSelectPl26 tierCGroupSelectPlaceable26 [680 → 688, 704 → 704, 760 → 760]

@[simp, arm64_norm, wp_norm] theorem tierCGroupSelect_context [RlpTierCHeapPlaced] :
    tierCGroupSelectPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupSelectPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCGroupSelect_libc [RlpTierCHeapPlaced] :
    tierCGroupSelectPl26.ρ "__libc" = tierCEnframeStoreAddrs.libc := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupSelectPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCGroupSelect_small [RlpTierCHeapPlaced] :
    tierCGroupSelectPl26.ρ "small_cnt_tab [musl_heap]" = tierCEnframeStoreAddrs.smallCntTab := by
  have hl : lookupBlockSym "small_cnt_tab [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupSelectPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCGroupSelect_med [RlpTierCHeapPlaced] :
    tierCGroupSelectPl26.ρ "med_cnt_tab [musl_heap]" = tierCEnframeStoreAddrs.medCntTab := by
  have hl : lookupBlockSym "med_cnt_tab [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupSelectPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupSelectPC26_rebase_fetch_0x2a0 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupSelectPC26.rebase b X).fetch (b + 672#64) =
      some (.addSubImm .W64 .ADD .x0 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c0#32) (r :=
    { off := 672, kind := .addLo12, sym := "__malloc_context" }) tierCGroupSelectPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupSelect26_code_eq tierCGroupSelect26_tree_size tierCGroupSelectPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupSelect_context] using
      (blk_target_ext_zero (lib := tierCGroupSelectLib26) (pl := tierCGroupSelectPl26)
        (r := { off := 672, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl


private theorem zext8_shl2_ule_iff (b : BitVec 8) (u : BitVec 64) :
    (BitVec.zeroExtend 64 b <<< 2).ule u = true ↔ 4 * b.toNat ≤ u.toNat := by
  have hb := b.isLt
  have h : (BitVec.zeroExtend 64 b <<< 2).toNat = 4 * b.toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.ule, decide_eq_true_eq, h]

private theorem cnt_tab_stride_check :
    (((List.range 9).all fun sc =>
      (List.range 3).all fun j =>
        let c := (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
        (2 ≤ c) && (c ≤ 31) && (c * slotStride sc + 20 ≤ 4096)) &&
     ((List.range 48).all fun sc =>
        (sc < 9) ||
        (let c := (medCntTabBytes.getD (sc % 4) 0#8).toNat
         (20 ≤ c) && (c ≤ 32) && ((25 < sc) || (c * slotStride sc + 20 ≤ 65536))))) = true := by
  decide +kernel

private theorem smallCnt_entry_bounds {sc j : Nat} (hsc : sc ≤ 8) (hj : j < 3) :
    let c := (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat
    2 ≤ c ∧ c ≤ 31 ∧ c * slotStride sc + 20 ≤ 4096 := by
  have h := (Bool.and_eq_true _ _).mp cnt_tab_stride_check
  have h1 := List.all_eq_true.mp h.1 sc (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h2

private theorem medCnt_entry_bounds {sc : Nat} (hsc9 : 9 ≤ sc) (hsc : sc < 48) :
    let c := (medCntTabBytes.getD (sc % 4) 0#8).toNat
    20 ≤ c ∧ c ≤ 32 ∧ (sc ≤ 25 → c * slotStride sc + 20 ≤ 65536) := by
  have h := (Bool.and_eq_true _ _).mp cnt_tab_stride_check
  have h1 := List.all_eq_true.mp h.2 sc (List.mem_range.mpr hsc)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with hlt | ⟨⟨hlo, hhi⟩, h25⟩
  · omega
  · exact ⟨hlo, hhi, fun hle => by rcases h25 with hgt | hbd; omega; exact hbd⟩

private theorem zext8_eq_ofNat (b : BitVec 8) :
    BitVec.zeroExtend 64 b = BitVec.ofNat 64 b.toNat := by bv_omega

private theorem med_cnt_addr_eq (medAddr : BitVec 64) {sc : Nat} (_hsc : sc < 48) :
    medAddr +
      BitVec.signExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) &&& 3#64)) =
    medAddr + BitVec.ofNat 64 (sc % 4) := by
  have h1 : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) &&& 3#64) =
      BitVec.ofNat 32 (sc % 4) := by
    have ha : BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) &&& 3#64) =
        BitVec.setWidth 32 (BitVec.ofNat 64 sc) &&& 3#32 := by bv_robdd
    rw [ha]
    apply BitVec.eq_of_toNat_eq
    change ((sc % (2 ^ 64)) % (2 ^ 32)) &&& 3 = (sc % 4) % (2 ^ 32)
    rw [Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.mod_mod_of_dvd _ (by decide),
      Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (by omega : sc % 4 < 2 ^ 32)]
  have hlt : (BitVec.ofNat 32 (sc % 4)).ult (1#32 <<< 31) = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    change (sc % 4) % (2 ^ 32) < 2 ^ 31
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hse : (BitVec.ofNat 32 (sc % 4)).signExtend 64 =
      (BitVec.ofNat 32 (sc % 4)).zeroExtend 64 := by revert hlt; bv_robdd
  have hz : (BitVec.ofNat 32 (sc % 4)).zeroExtend 64 = BitVec.ofNat 64 (sc % 4) := by bv_omega
  rw [h1, hse, hz]

private theorem small_cnt_addr_eq (smAddr : BitVec 64) {sc : Nat} (hsc : sc ≤ 8) :
    smAddr + (BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc <<< 1)) =
      smAddr + BitVec.ofNat 64 (3 * sc) := by
  have hm : BitVec.ofNat 64 sc + (BitVec.ofNat 64 sc <<< 1) = BitVec.ofNat 64 (3 * sc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    change (sc % (2 ^ 64) + ((sc % (2 ^ 64)) <<< 1) % (2 ^ 64)) % (2 ^ 64) = (3 * sc) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : sc * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sc + sc * 2 ^ 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 3 * sc < 2 ^ 64)]
    omega
  rw [hm]

private theorem cmp_sc8_slt {sc : Nat} (hsc : sc < 48) :
    ((8#32).slt (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) = true) ↔ 9 ≤ sc := by
  have hw : BitVec.setWidth 32 (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := by bv_omega
  rw [hw, BitVec.slt, decide_eq_true_eq]
  have hs1 : (8#32).toInt = 8 := rfl
  have hs2 : (BitVec.ofNat 32 sc).toInt = (sc : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
    simp [show ¬ (2 * sc ≥ 2 ^ 32) by omega]
  rw [hs1, hs2]; omega

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_count [RlpTierCHeapPlaced]
    (s : State) (m useOld : BitVec 64) (sc : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hmNe0 : m ≠ 0#64)
    (hpc : s.pc = tierCGroupSelectPl26.base + 664#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = m)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    let Pre :=
      ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
      (tierCEnframeStoreAddrs.medCntTab ↦ᵣ medCntTabBytes) ∗
      (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗ Frame
    SepWP (tierCGroupSelectPC26.rebase tierCGroupSelectPl26.base (fun _ => none)) (tierCGroupSelectPl26.base + 820#64) s Pre
      (fun sf P_f => ∃ cnt, 1 ≤ cnt ∧ cnt ≤ 32 ∧
        cnt * slotStride sc ≤ 1048575 ∧
        (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) ∧
        (sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat) ∧
        (cnt = 1 → 9 ≤ sc) ∧
        cnt = Cost.cntRaw sc useOld.toNat ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x19 = m ∧ sf.readReg64 .x2 = useOld ∧ sf.readReg64 .x4 = 4096#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Pre)
      (fun _ => ⌜False⌝) := by
  intro Pre

  conv => arg 4; dsimp only [Pre]
  have hm0 : (m == 0#64) = false := beq_false_of_ne hmNe0
  have hoff_u := ctx_off_usage (ctxAddr := tierCEnframeStoreAddrs.ctx) hsc
  have ⟨hslo, hshi⟩ := slotStride_bounds_48 hsc
  wp_steps
  wp_if hgt8
  · have hsc9 : 9 ≤ sc := (cmp_sc8_slt hsc).mp hgt8
    have ⟨hmed_lo, hmed_hi, hmed_25⟩ := medCnt_entry_bounds hsc9 hsc
    obtain ⟨RestM, hsp_med⟩ := split_medCnt_ro tierCEnframeStoreAddrs.medCntTab hsc
      ((tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗ Frame)
    have hmad := med_cnt_addr_eq tierCEnframeStoreAddrs.medCntTab hsc
    refine SepWP.join_same (pc_join := tierCGroupSelectPl26.base + 780#64)
      (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ PureStatePres s sj ∧ sj.mem = s.mem ∧ sj.physMemAvail = s.physMemAvail ∧
        sj.readReg64 .x19 = m ∧ sj.readReg64 .x2 = useOld ∧ sj.readReg64 .x4 = 4096#64 ∧
        sj.readReg64 .x20 = BitVec.ofNat 64 (medCntTabBytes.getD (sc % 4) 0#8).toNat ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sj.readReg64 r = s.readReg64 r)) ?_ ?_
    ·
      conv => arg 4; simp only [sepConj_assoc]; rw [hsp_med]
      wp_steps
      conv => arg 4; rw [← hsp_med]
      refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
        by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat], ?_⟩, by sep_entail⟩
      intro r hr0 hr1 hr2 hr4 hr19 hr20
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr20, State.readReg64_writeReg64_ne _ _ _ _ hr19,
        State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr2,
        State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr0]
    · intro sj1 hj1pc hj1run ⟨hsp1, hal1, hpsp1, hmem1, hphys1, h19_1, h2_1, h4_1, h20_1, hr1⟩
      change SepWP _ (tierCGroupSelectPl26.base + 820#64) sj1 Pre _ _
      have hl1 := tierCAllocatorVm_group_usage_loop
        (medCntTabBytes.getD (sc % 4) 0#8).toNat sj1 useOld Pre
        (by omega) hmed_hi hj1pc hj1run h20_1 h2_1
      refine SepWP.seq hl1 ?_
      intro sj2 P2 hj2pc hj2run ⟨cnt1, hc1lo, hc1hi, hhalf1, _, hsp2, hal2, hpsp2, hmem2, hphys2, h1_2, h20_2, hr2, hP2⟩
      subst hP2
      have h27_2 : sj2.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) := by
        rw [hr2 .x27 (by decide) (by decide) (by decide),
          hr1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx27]
      have hl2 := tierCAllocatorVm_group_size_loop cnt1 sj2 (slotStride sc) Pre
        hc1lo (by omega) hslo hshi hj2pc hj2run h20_2 h27_2 h1_2
      refine SepWP.mono hl2 ?_
      intro sf P_f _ _ ⟨cnt2, hc2lo, hc2hi, hprod, hhalf2, hsfrun, hsp3, hal3, hpsp3, hmem3, hphys3, h20_3, hr3, hPf⟩
      have hraw : cnt2 = Cost.cntRaw sc useOld.toNat := by
        rw [hhalf2 8 (by omega), hhalf1 8 (by omega)]
        simp only [Cost.cntRaw, Cost.medCnt, show ¬ sc < 9 by omega, ↓reduceIte]
      have hreg : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r := fun r h0 h1 h2 _ h4 h19 h20 =>
        (hr3 r h0 h20).trans ((hr2 r h0 h1 h20).trans (hr1 r h0 h1 h2 h4 h19 h20))
      refine ⟨cnt2, hc2lo, by omega, hprod, fun h25 => ?_, fun hle8 => by omega,
        fun _ => hsc9, hraw, hsfrun, hsp3.trans (hsp2.trans hsp1), hal3.trans (hal2.trans hal1),
        (hpsp1.trans hpsp2).trans hpsp3, hmem3.trans (hmem2.trans hmem1), hphys3.trans (hphys2.trans hphys1),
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
    obtain ⟨RestS, hsp_sm⟩ := split_smallCnt_ro tierCEnframeStoreAddrs.smallCntTab hsc8 Frame
    have hsad := small_cnt_addr_eq tierCEnframeStoreAddrs.smallCntTab hsc8
    conv => arg 4; simp only [sepConj_assoc]; rw [hsp_sm, ← hsad]
    wp_steps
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
        by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
        by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat],
        by simpa using hx21, by simpa using hx23, by simpa using hx22,
        by simpa using hx24, by simpa using hx27, ?_, by simp only [Pre]⟩
      intro r h0 h1 h2 h3 h4 h19 h20
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h19,
        State.readReg64_writeReg64_ne _ _ _ _ h4, State.readReg64_writeReg64_ne _ _ _ _ h3,
        State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
        State.readReg64_writeReg64_ne _ _ _ _ h0]
    · wp_steps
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
          by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
          by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat],
          by simpa using hx21, by simpa using hx23, by simpa using hx22,
          by simpa using hx24, by simpa using hx27, ?_, by simp only [Pre]⟩
        intro r h0 h1 h2 h3 h4 h19 h20
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h19,
          State.readReg64_writeReg64_ne _ _ _ _ h4, State.readReg64_writeReg64_ne _ _ _ _ h3,
          State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
          State.readReg64_writeReg64_ne _ _ _ _ h0]
      · wp_steps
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
          by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
          by simp, by simp, by simp, by simp [-BitVec.ofNat_toNat, zext8_eq_ofNat],
          by simpa using hx21, by simpa using hx23, by simpa using hx22,
          by simpa using hx24, by simpa using hx27, ?_, by simp only [Pre]⟩
        intro r h0 h1 h2 h3 h4 h19 h20
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h19,
          State.readReg64_writeReg64_ne _ _ _ _ h4, State.readReg64_writeReg64_ne _ _ _ _ h3,
          State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
          State.readReg64_writeReg64_ne _ _ _ _ h0]

end CaseStudies.AlloyRlp.Proofs
