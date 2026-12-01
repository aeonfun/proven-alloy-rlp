module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupRouteMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupRoute 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [820 → 856, 944 → 976]

private theorem cnt_ult_33 {cnt : Nat} (hhi : cnt ≤ 32) :
    (BitVec.ofNat 64 cnt).ult 33#64 = true := by
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
  change cnt % (2 ^ 64) < 33
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem cnt64_bit31_false {cnt : Nat} (hhi : cnt ≤ 32) :
    (BitVec.ofNat 64 cnt)[31] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  change Nat.testBit (cnt % (2 ^ 64)) 31 = false
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Nat.testBit_lt_two_pow (by omega)

private theorem cnt32_bit29_false {cnt : Nat} (hhi : cnt ≤ 32) :
    (BitVec.ofNat 32 cnt)[29] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  change Nat.testBit (cnt % (2 ^ 32)) 29 = false
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Nat.testBit_lt_two_pow (by omega)

private theorem and_m32_eq_self (v m32 : BitVec 64)
    (hm32 : m32 = (1#64 <<< 32) - 1#64) (hlt : v.ult 33#64 = true) :
    v &&& m32 = v := by
  subst hm32; revert hlt; bv_robdd

private theorem lsl2_and_m32_eq {cnt : Nat} (hhi : cnt ≤ 32) (m32 : BitVec 64)
    (hm32 : m32 = (1#64 <<< 32) - 1#64) :
    BitVec.setWidth 64 (BitVec.ofNat 32 cnt <<< 2) &&& m32 = BitVec.ofNat 64 (4 * cnt) := by
  subst hm32
  have h1 : BitVec.setWidth 64 (BitVec.ofNat 32 cnt <<< 2) = (BitVec.ofNat 64 cnt) <<< 2 := by
    have hw : BitVec.ofNat 32 cnt = BitVec.setWidth 32 (BitVec.ofNat 64 cnt) := by bv_omega
    have hlt := cnt_ult_33 hhi
    rw [hw]; revert hlt; bv_robdd
  have hsh : BitVec.ofNat 64 (4 * cnt) = (BitVec.ofNat 64 cnt) <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    change (4 * cnt) % (2 ^ 64) = ((cnt % (2 ^ 64)) <<< 2) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), Nat.shiftLeft_eq]
    congr 1; omega
  have hlt := cnt_ult_33 hhi
  rw [h1, hsh]; revert hlt; bv_robdd

private theorem mul_stride_cnt_eq {cnt stride : Nat} :
    BitVec.ofNat 64 stride * BitVec.ofNat 64 cnt = BitVec.ofNat 64 (cnt * stride) := by
  rw [Nat.mul_comm]; exact (BitVec.ofNat_mul stride cnt).symm

theorem tierCAllocatorVm_group_count_check [RlpTierCHeapPlaced]
    (target_pc : BitVec 64) (s : State) (sc cnt : Nat) (P : SepProp)
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hsc : sc < 48) (hlo : 2 ≤ cnt) (hhi : cnt ≤ 32)
    (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hpc : s.pc = tierCGroupRoutePl26.base + 836#64) (hrun : s.status = .Running)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx1 : s.readReg64 .x1 = 2048#64)
    (hNested : ∀ sn : State, sn.pc = tierCGroupRoutePl26.base + 1636#64 → sn.status = .Running →
      sn.sp = s.sp → sn.spAligned = s.spAligned → PureStatePres s sn → sn.mem = s.mem → sn.physMemAvail = s.physMemAvail →
      ValidNestedCnt sc cnt →
      sn.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc) →
      sn.readReg64 .x20 = BitVec.ofNat 64 cnt →
      sn.readReg64 .x28 = BitVec.ofNat 64 cnt →
      (∀ r, r ≠ .x0 → r ≠ .x3 → sn.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none)) target_pc sn P post oom)
    (hRoot : ∀ sr : State, sr.pc = tierCGroupRoutePl26.base + 860#64 → sr.status = .Running →
      sr.sp = s.sp → sr.spAligned = s.spAligned → PureStatePres s sr → sr.mem = s.mem → sr.physMemAvail = s.physMemAvail →
      2048 < cnt * slotStride sc + 16 →
      cnt * slotStride sc ≤ 1048575 →
      (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) →
      sr.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc) →
      sr.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt) →
      sr.readReg64 .x20 = BitVec.ofNat 64 cnt →
      sr.readReg64 .x28 = BitVec.ofNat 64 cnt →
      (∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x6 → sr.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none)) target_pc sr P post oom) :
    SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none)) target_pc s P post oom := by

  have ⟨_, hshi⟩ := slotStride_bounds_48 hsc
  have hbd : cnt * slotStride sc ≤ 32 * 131056 := Nat.mul_le_mul hhi hshi
  wp_steps
  wp_if hls
  · rw [mul_stride_cnt_eq] at hls
    have hle2048 : cnt * slotStride sc + 16 ≤ 2048 := by
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hls
      change ((cnt * slotStride sc) % (2 ^ 64) + 16) % (2 ^ 64) ≤ 2048 at hls
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hls; exact hls
    have hvnc : ValidNestedCnt sc cnt := by
      refine ⟨hlo, hhi, hle2048, fun h8 => ?_⟩
      obtain ⟨j, hj, rfl⟩ := hsm h8
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    refine hNested _ rfl (by simp [hrun]) (by simp) (by simp [State.spAligned]) psp_rfl rfl rfl hvnc
      (by simpa using mul_stride_cnt_eq) (by simpa using hx20) (by simpa using hx28) ?_
    intro r hr0 hr3
    simp only [State.readReg64_setPC, State.readReg64_setPState,
      State.readReg64_writeReg64_ne _ _ _ _ hr3, State.readReg64_writeReg64_ne _ _ _ _ hr0]
  · rw [mul_stride_cnt_eq] at hls
    have hgt2048 : 2048 < cnt * slotStride sc + 16 := by
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hls
      change ¬ (((cnt * slotStride sc) % (2 ^ 64) + 16) % (2 ^ 64) ≤ 2048) at hls
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hls; omega
    refine SepWP.join_same (pc_join := tierCGroupRoutePl26.base + 860#64)
      (fun sr => sr.sp = s.sp ∧ sr.spAligned = s.spAligned ∧ PureStatePres s sr ∧ sr.mem = s.mem ∧ sr.physMemAvail = s.physMemAvail ∧
        sr.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc) ∧
        sr.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt) ∧
        sr.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sr.readReg64 .x28 = BitVec.ofNat 64 cnt ∧
        ∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x6 → sr.readReg64 r = s.readReg64 r) ?_ ?_
    ·
      wp_steps
      refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
        by simpa using mul_stride_cnt_eq, ?_, by simpa using hx20, by simpa using hx28, ?_⟩,
        by sep_entail⟩
      · simp [cnt32_bit29_false hhi]
        exact lsl2_and_m32_eq hhi _ rfl
      · intro r hr0 hr3 hr6
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr3,
          State.readReg64_writeReg64_ne _ _ _ _ hr0]
    · intro sr hpcr hrunr ⟨hspr, halr, hpspr, hmemr, hphysr, h0r, h6r, h20r, h28r, hrr⟩
      exact hRoot sr hpcr hrunr hspr halr hpspr hmemr hphysr hgt2048 hprod h25 h0r h6r h20r h28r hrr

theorem tierCAllocatorVm_group_count_dispatch [RlpTierCHeapPlaced]
    (target_pc : BitVec 64) (s : State) (sc cnt : Nat) (P : SepProp)
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hsc : sc < 48) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hc1 : cnt = 1 → 9 ≤ sc)
    (hpc : s.pc = tierCGroupRoutePl26.base + 820#64) (hrun : s.status = .Running)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hNested : ∀ (cnt' : Nat) (sn : State),
      sn.pc = tierCGroupRoutePl26.base + 1636#64 → sn.status = .Running →
      sn.sp = s.sp → sn.spAligned = s.spAligned → PureStatePres s sn → sn.mem = s.mem → sn.physMemAvail = s.physMemAvail →
      ValidNestedCnt sc cnt' →
      sn.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc) →
      sn.readReg64 .x20 = BitVec.ofNat 64 cnt' →
      sn.readReg64 .x28 = BitVec.ofNat 64 cnt' →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x28 →
        sn.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none)) target_pc sn P post oom)
    (hRoot : ∀ (cnt' : Nat) (sr : State),
      sr.pc = tierCGroupRoutePl26.base + 860#64 → sr.status = .Running →
      sr.sp = s.sp → sr.spAligned = s.spAligned → PureStatePres s sr → sr.mem = s.mem → sr.physMemAvail = s.physMemAvail →
      cnt' = Cost.cntBump sc cnt → 1 ≤ cnt' → cnt' ≤ 32 →
      2048 < cnt' * slotStride sc + 16 →
      cnt' * slotStride sc ≤ 1048575 →
      (sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536) →
      sr.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc) →
      sr.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt') →
      sr.readReg64 .x20 = BitVec.ofNat 64 cnt' →
      sr.readReg64 .x28 = BitVec.ofNat 64 cnt' →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → r ≠ .x20 → r ≠ .x28 →
        sr.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none)) target_pc sr P post oom) :
    SepWP (tierCGroupRoutePC26.rebase tierCGroupRoutePl26.base (fun _ => none)) target_pc s P post oom := by

  have ⟨_, hshi⟩ := slotStride_bounds_48 hsc
  wp_steps
  wp_if heq1
  · have hcnt1 : cnt = 1 := by
      have hw : BitVec.setWidth 32 (BitVec.ofNat 64 cnt) = BitVec.ofNat 32 cnt := by bv_omega
      simp only [BitVec.truncate_eq_setWidth] at heq1
      rw [hw] at heq1
      have ht := congrArg BitVec.toNat heq1
      simp only [BitVec.toNat_ofNat] at ht
      change cnt % (2 ^ 32) = 1 at ht
      rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    subst hcnt1
    have hsc9 : 9 ≤ sc := hc1 rfl
    wp_steps
    wp_if hhi1
    · have hgt2048 : 2048 < 1 * slotStride sc + 16 := by
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi1
        change 2048 < (slotStride sc % (2 ^ 64) + 16) % (2 ^ 64) at hhi1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hhi1; omega
      refine SepWP.join_same (pc_join := tierCGroupRoutePl26.base + 860#64)
        (fun sr => sr.sp = s.sp ∧ sr.spAligned = s.spAligned ∧ PureStatePres s sr ∧ sr.mem = s.mem ∧ sr.physMemAvail = s.physMemAvail ∧
          sr.readReg64 .x0 = BitVec.ofNat 64 (1 * slotStride sc) ∧
          sr.readReg64 .x6 = BitVec.ofNat 64 (4 * 1) ∧
          sr.readReg64 .x20 = BitVec.ofNat 64 1 ∧
          sr.readReg64 .x28 = BitVec.ofNat 64 1 ∧
          ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → r ≠ .x20 → r ≠ .x28 →
            sr.readReg64 r = s.readReg64 r) ?_ ?_
      ·
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
          by simp, by simp, by simpa using hx20, by simp, ?_⟩, by sep_entail⟩
        intro r hr0 hr1 _ hr6 _ hr28
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr0,
          State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr28]
      · intro sr hpcr hrunr ⟨hspr, halr, hpspr, hmemr, hphysr, h0r, h6r, h20r, h28r, hrr⟩
        exact hRoot 1 sr hpcr hrunr hspr halr hpspr hmemr hphysr
          (by simp only [Cost.cntBump]; split <;> omega) (by omega) (by omega) hgt2048 hprod h25
          h0r h6r h20r h28r hrr
    · have hle2048 : slotStride sc + 16 ≤ 2048 := by
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi1
        change ¬ (2048 < (slotStride sc % (2 ^ 64) + 16) % (2 ^ 64)) at hhi1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hhi1; omega
      refine SepWP.join_same (pc_join := tierCGroupRoutePl26.base + 836#64)
        (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ PureStatePres s sj ∧ sj.mem = s.mem ∧ sj.physMemAvail = s.physMemAvail ∧
          sj.readReg64 .x20 = BitVec.ofNat 64 2 ∧ sj.readReg64 .x28 = BitVec.ofNat 64 2 ∧
          sj.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧ sj.readReg64 .x1 = 2048#64 ∧
          ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → r ≠ .x28 → sj.readReg64 r = s.readReg64 r) ?_ ?_
      ·
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
          by simp, by simp, by simpa using hx24, by simp, ?_⟩, by sep_entail⟩
        intro r hr0 hr1 hr20 hr28
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr20, State.readReg64_writeReg64_ne _ _ _ _ hr28,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr1]
      · intro sj hjpc hjrun ⟨hsp, hal, hpsp, hmem, hphys, hj20, hj28, hj24, hj1, hjr⟩
        exact tierCAllocatorVm_group_count_check target_pc sj sc 2 P hsc
          (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
          hjpc hjrun hj20 hj28 hj24 hj1
          (fun sn hpcn hrunn hspn haln hpspn hmemn hphysn hvnc h0n h20n h28n hrn =>
            hNested 2 sn hpcn hrunn (hspn.trans hsp) (haln.trans hal) (hpsp.trans hpspn) (hmemn.trans hmem) (hphysn.trans hphys)
              hvnc h0n h20n h28n fun r h0 h1 h3 h20 h28 => (hrn r h0 h3).trans (hjr r h0 h1 h20 h28))
          (fun sr hpcr hrunr hspr halr hpspr hmemr hphysr hgt hpr h25' h0r h6r h20r h28r hrr =>
            hRoot 2 sr hpcr hrunr (hspr.trans hsp) (halr.trans hal) (hpsp.trans hpspr) (hmemr.trans hmem) (hphysr.trans hphys)
              (by simp only [Cost.cntBump, true_and, hle2048, ite_true])
              (by omega) (by omega) hgt hpr h25' h0r h6r h20r h28r
              fun r h0 h1 h3 h6 h20 h28 => (hrr r h0 h3 h6).trans (hjr r h0 h1 h20 h28))
  · have hge2 : 2 ≤ cnt := by
      apply Classical.byContradiction; intro hlt
      have hc : cnt = 1 := by omega
      subst hc; exact heq1 rfl
    exact tierCAllocatorVm_group_count_check target_pc _ sc cnt P hsc
      hge2 hhi hprod h25 hsm rfl (by simp [hrun])
      (by simpa using hx20)
      (by simp [cnt64_bit31_false hhi]; exact and_m32_eq_self _ _ rfl (cnt_ult_33 hhi))
      (by simpa using hx24) (by simp)
      (fun sn hpcn hrunn hspn haln hpspn hmemn hphysn hvnc h0n h20n h28n hrn =>
        hNested cnt sn hpcn hrunn (hspn.trans (by simp)) (haln.trans (by simp [State.spAligned]))
          (PureStatePres.trans psp_rfl hpspn) hmemn hphysn hvnc h0n h20n h28n fun r h0 h1 h3 _ h28 => by
            rw [hrn r h0 h3]
            simp only [State.readReg64_setPC, State.readReg64_setPState,
              State.readReg64_writeReg64_ne _ _ _ _ h1, State.readReg64_writeReg64_ne _ _ _ _ h28])
      (fun sr hpcr hrunr hspr halr hpspr hmemr hphysr hgt hpr h25' h0r h6r h20r h28r hrr =>
        hRoot cnt sr hpcr hrunr (hspr.trans (by simp)) (halr.trans (by simp [State.spAligned]))
          (PureStatePres.trans psp_rfl hpspr) hmemr hphysr
          (by simp only [Cost.cntBump]; split <;> omega) (by omega) hhi hgt hpr h25' h0r h6r h20r h28r
          fun r h0 h1 h3 h6 _ h28 => by
            rw [hrr r h0 h3 h6]
            simp only [State.readReg64_setPC, State.readReg64_setPState,
              State.readReg64_writeReg64_ne _ _ _ _ h1, State.readReg64_writeReg64_ne _ _ _ _ h28])

end CaseStudies.AlloyRlp.Proofs
