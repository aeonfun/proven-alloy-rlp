module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotGroupPrefix
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Actual root/nested dispatch, including the special count-one bump.
The two continuations are local real-code composition cuts, not a final
allocator or decoder premise. -/

theorem raw_slot_count_check_mem [RlpRawPlaced]
    (target_pc : BitVec 64) (s : State) (sc cnt : Nat) (P : SepProp)
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hsc : sc < 48) (hlo : 2 ≤ cnt) (hhi : cnt ≤ 32) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hpc : s.pc = rawPl26.base + allocSlotOff_cnt_check) (hrun : s.status = .Running)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt) (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc)) (hx1 : s.readReg64 .x1 = 2048#64)
    (hNested : ∀ sn : State, sn.pc = rawPl26.base + allocSlotOff_nested → sn.status = .Running → sn.mem = s.mem →
      sn.sp = s.sp → sn.spAligned = s.spAligned → RawSlotPureStatePres s sn → ValidNestedCnt sc cnt →
      sn.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc) → sn.readReg64 .x20 = BitVec.ofNat 64 cnt →
      sn.readReg64 .x28 = BitVec.ofNat 64 cnt → (∀ r, r ≠ .x0 → r ≠ .x3 → sn.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) target_pc sn P post oom)
    (hRoot : ∀ sr : State, sr.pc = rawPl26.base + allocSlotOff_root → sr.status = .Running → sr.mem = s.mem →
      sr.sp = s.sp → sr.spAligned = s.spAligned → RawSlotPureStatePres s sr → 2048 < cnt * slotStride sc + 16 →
      cnt * slotStride sc ≤ 1048575 → (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) →
      sr.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc) → sr.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt) →
      sr.readReg64 .x20 = BitVec.ofNat 64 cnt → sr.readReg64 .x28 = BitVec.ofNat 64 cnt →
      (∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x6 → sr.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) target_pc sr P post oom) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) target_pc s P post oom := by
  dsimp only [allocSlotOff_cnt_check] at hpc
  have ⟨_, hshi⟩ := slotStride_bounds_48 hsc; have hbd : cnt * slotStride sc ≤ 32 * 131056 := Nat.mul_le_mul hhi hshi
  have hmul_eq : BitVec.ofNat 64 (slotStride sc) * BitVec.ofNat 64 cnt = BitVec.ofNat 64 (cnt * slotStride sc) := by
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  wp_sym_steps; wp_if hls
  · have hle2048 : cnt * slotStride sc + 16 ≤ 2048 := by
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hls
      change ((cnt * slotStride sc) % (2 ^ 64) + 16) % (2 ^ 64) ≤ 2048 at hls
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hls; exact hls
    have hvnc : ValidNestedCnt sc cnt := ⟨hlo, hhi, hle2048, fun h8 => by
      obtain ⟨j, hj, rfl⟩ := hsm h8; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp⟩
    exact hNested _ rfl (by simp [hrun]) rfl (by simp) (by simp [State.spAligned]) (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) hvnc
      (by simp) (by simpa using hx20) (by simpa using hx28) fun r h0 h3 => by
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h0]
  · have hgt2048 : 2048 < cnt * slotStride sc + 16 := by
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hls
      change ¬ (((cnt * slotStride sc) % (2 ^ 64) + 16) % (2 ^ 64) ≤ 2048) at hls
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hls; omega
    refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_root)
      (fun sr => sr.mem = s.mem ∧ sr.sp = s.sp ∧ sr.spAligned = s.spAligned ∧ RawSlotPureStatePres s sr ∧
        sr.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc) ∧ sr.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt) ∧
        sr.readReg64 .x20 = BitVec.ofNat 64 cnt ∧ sr.readReg64 .x28 = BitVec.ofNat 64 cnt ∧
        ∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x6 → sr.readReg64 r = s.readReg64 r) ?_
      (fun sr hpcr hrunr ⟨hm, hs, ha, hp, h0, h6, h20, h28, hr⟩ =>
        hRoot sr hpcr hrunr hm hs ha hp hgt2048 hprod h25 h0 h6 h20 h28 hr)
    dsimp only [allocSlotOff_root]; wp_sym_steps
    have hb29 : (BitVec.ofNat 32 cnt)[29] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]; change Nat.testBit (cnt % (2 ^ 32)) 29 = false
      rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.testBit_lt_two_pow (by omega)
    refine SepWP.done rfl (by simp [hrun]) ⟨⟨rfl, by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
      by simp, ?_, by simpa using hx20, by simpa using hx28, fun r h0 h3 h6 => by
        simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64_ne _ _ _ _ h6,
          State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h0]⟩, by sep_entail⟩
    simp [hb29]
    have h1 : BitVec.setWidth 64 (BitVec.ofNat 32 cnt <<< 2) = BitVec.ofNat 64 (4 * cnt) := by bv_omega
    have h2 : (BitVec.ofNat 64 (4 * cnt)).ult 133#64 = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
      change (4 * cnt) % (2 ^ 64) < 133; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]; revert h2; bv_robdd

theorem raw_slot_count_dispatch_mem [RlpRawPlaced]
    (target_pc : BitVec 64) (s : State) (sc cnt : Nat) (P : SepProp)
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hsc : sc < 48) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hsm : sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat)
    (hc1 : cnt = 1 → 9 ≤ sc) (hpc : s.pc = rawPl26.base + allocSlotOff_cnt_join) (hrun : s.status = .Running)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc)) (hx4 : s.readReg64 .x4 = 4096#64)
    (hNested : ∀ (cnt' : Nat) (sn : State),
      sn.pc = rawPl26.base + allocSlotOff_nested → sn.status = .Running → sn.mem = s.mem → sn.sp = s.sp →
      sn.spAligned = s.spAligned → RawSlotPureStatePres s sn → ValidNestedCnt sc cnt' →
      sn.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc) → sn.readReg64 .x20 = BitVec.ofNat 64 cnt' →
      sn.readReg64 .x28 = BitVec.ofNat 64 cnt' →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x28 → sn.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) target_pc sn P post oom)
    (hRoot : ∀ (cnt' : Nat) (sr : State),
      sr.pc = rawPl26.base + allocSlotOff_root → sr.status = .Running → sr.mem = s.mem → sr.sp = s.sp →
      sr.spAligned = s.spAligned → RawSlotPureStatePres s sr → cnt' = Cost.cntBump sc cnt → 1 ≤ cnt' → cnt' ≤ 32 →
      2048 < cnt' * slotStride sc + 16 → cnt' * slotStride sc ≤ 1048575 →
      (sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536) →
      sr.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc) → sr.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt') →
      sr.readReg64 .x20 = BitVec.ofNat 64 cnt' → sr.readReg64 .x28 = BitVec.ofNat 64 cnt' →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → r ≠ .x20 → r ≠ .x28 → sr.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) target_pc sr P post oom) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) target_pc s P post oom := by
  dsimp only [allocSlotOff_cnt_join] at hpc; have ⟨_, hshi⟩ := slotStride_bounds_48 hsc; wp_sym_steps; wp_if heq1
  · have hcnt1 : cnt = 1 := by
      have hw : BitVec.setWidth 32 (BitVec.ofNat 64 cnt) = BitVec.ofNat 32 cnt := by bv_omega
      have ht := congrArg BitVec.toNat (hw ▸ heq1); simp only [BitVec.toNat_ofNat] at ht
      change cnt % (2 ^ 32) = 1 at ht; rw [Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    subst hcnt1; have hsc9 : 9 ≤ sc := hc1 rfl; wp_sym_steps; wp_if hhi1
    · have hgt2048 : 2048 < 1 * slotStride sc + 16 := by
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi1
        change 2048 < (slotStride sc % (2 ^ 64) + 16) % (2 ^ 64) at hhi1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hhi1; omega
      refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_root)
        (fun sr => sr.mem = s.mem ∧ sr.sp = s.sp ∧ sr.spAligned = s.spAligned ∧ RawSlotPureStatePres s sr ∧
          sr.readReg64 .x0 = BitVec.ofNat 64 (1 * slotStride sc) ∧ sr.readReg64 .x6 = BitVec.ofNat 64 (4 * 1) ∧
          sr.readReg64 .x20 = BitVec.ofNat 64 1 ∧ sr.readReg64 .x28 = BitVec.ofNat 64 1 ∧
          ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → r ≠ .x20 → r ≠ .x28 → sr.readReg64 r = s.readReg64 r) ?_
        (fun sr hpcr hrunr ⟨hm, hs, ha, hp, h0, h6, h20, h28, hr⟩ =>
          hRoot 1 sr hpcr hrunr hm hs ha hp (by simp only [Cost.cntBump]; split <;> omega)
            (by omega) (by omega) hgt2048 hprod h25 h0 h6 h20 h28 hr)
      dsimp only [allocSlotOff_root]; wp_sym_steps
      refine SepWP.done rfl (by simp [hrun]) ⟨⟨rfl, by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
        by simp, by simp, by simpa using hx20, by simp, fun r h0 h1 _ h6 _ h28 => by
          simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64_ne _ _ _ _ h6,
            State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h1,
            State.readReg64_writeReg64_ne _ _ _ _ h28]⟩, by sep_entail⟩
    · have hle2048 : slotStride sc + 16 ≤ 2048 := by
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi1
        change ¬ (2048 < (slotStride sc % (2 ^ 64) + 16) % (2 ^ 64)) at hhi1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hhi1; omega
      refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_cnt_check)
        (fun sj => sj.mem = s.mem ∧ sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
          sj.readReg64 .x20 = BitVec.ofNat 64 2 ∧ sj.readReg64 .x28 = BitVec.ofNat 64 2 ∧
          sj.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧ sj.readReg64 .x1 = 2048#64 ∧
          ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → r ≠ .x28 → sj.readReg64 r = s.readReg64 r) ?_ ?_
      · dsimp only [allocSlotOff_cnt_check]; wp_sym_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨rfl, by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp, by simpa using hx24, by simp, fun r h0 h1 h20 h28 => by
            simp only [State.readReg64_setPC, State.readReg64_setPState, State.readReg64_writeReg64_ne _ _ _ _ h20,
              State.readReg64_writeReg64_ne _ _ _ _ h28, State.readReg64_writeReg64_ne _ _ _ _ h0,
              State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, by sep_entail⟩
      · intro sj hjpc hjrun ⟨hmj, hspj, halj, hpspj, hj20, hj28, hj24, hj1, hjr⟩
        exact raw_slot_count_check_mem target_pc sj sc 2 P hsc
          (by omega) (by omega) (by omega) (fun _ => by omega) (fun _ => by omega) hjpc hjrun hj20 hj28 hj24 hj1
          (fun sn hp hr hm hs ha hp2 hv h0 h20 h28 hrg => hNested 2 sn hp hr (hm.trans hmj)
            (hs.trans hspj) (ha.trans halj) (hpspj.trans hp2) hv h0 h20 h28
            fun r r0 r1 r3 r20 r28 => (hrg r r0 r3).trans (hjr r r0 r1 r20 r28))
          (fun sr hp hr hm hs ha hp2 hgt hpr h25' h0 h6 h20 h28 hrg => hRoot 2 sr hp hr (hm.trans hmj)
            (hs.trans hspj) (ha.trans halj) (hpspj.trans hp2) (by simp only [Cost.cntBump, true_and, hle2048, ite_true])
            (by omega) (by omega) hgt hpr h25' h0 h6 h20 h28
            fun r r0 r1 r3 r6 r20 r28 => (hrg r r0 r3 r6).trans (hjr r r0 r1 r20 r28))
  · have hge2 : 2 ≤ cnt := Classical.byContradiction fun hlt => heq1 (by obtain rfl : cnt = 1 := (by omega); rfl)
    have hb31 : (BitVec.ofNat 64 cnt)[31] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]; change Nat.testBit (cnt % (2 ^ 64)) 31 = false
      rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.testBit_lt_two_pow (by omega)
    have hand32 : BitVec.ofNat 64 cnt &&& 4294967295#64 = BitVec.ofNat 64 cnt := by
      have hlt : (BitVec.ofNat 64 cnt).ult 33#64 = true := by
        rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
        change cnt % (2 ^ 64) < 33; rw [Nat.mod_eq_of_lt (by omega)]; omega
      revert hlt; bv_robdd
    exact raw_slot_count_check_mem target_pc _ sc cnt P hsc hge2 hhi hprod h25 hsm rfl (by simp [hrun])
      (by simpa using hx20) (by simp [hb31]; exact hand32) (by simpa using hx24) (by simp)
      (fun sn hp hr hm hs ha hp2 hv h0 h20 h28 hrg => hNested cnt sn hp hr hm
        (hs.trans (by simp)) (ha.trans (by simp [State.spAligned])) (RawSlotPureStatePres.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) hp2)
        hv h0 h20 h28 fun r r0 r1 r3 _ r28 => (hrg r r0 r3).trans (by
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r28]))
      (fun sr hp hr hm hs ha hp2 hgt hpr h25' h0 h6 h20 h28 hrg => hRoot cnt sr hp hr hm
        (hs.trans (by simp)) (ha.trans (by simp [State.spAligned])) (RawSlotPureStatePres.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) hp2)
        (by simp only [Cost.cntBump]; split <;> omega) (by omega) hhi hgt hpr h25' h0 h6 h20 h28
        fun r r0 r1 r3 r6 _ r28 => (hrg r r0 r3 r6).trans (by
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r28]))


end CaseStudies.AlloyRlp.Proofs.Raw
