/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootRound

public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage4

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem tierCAllocatorVm_group_root_mmap_prep [RlpTierCHeapPlaced]
    (s : State) (sc req cnt' : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hlo : 1 ≤ cnt') (hhi : cnt' ≤ 32)
    (hgt2048 : 2048 < cnt' * slotStride sc + 16)
    (hprod : cnt' * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536)
    (hpc : s.pc = tierCGroupSizePl26.base + 1036#64) (hrun : s.status = .Running)
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        Cost.RootLenOk sc cnt' len (s.readReg64 .x2) (s.readReg64 .x5) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        TierCNoStorePres s sf ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  have ⟨hslo, hshi⟩ := slotStride_bounds_48 hsc
  have h1M := stride_prod_plus16_le hsc hprod
  have hc_25 : sc ≤ 25 → cnt' * slotStride sc + 16 ≤ 65536 := fun hs => by have := h25 hs; omega
  have h1_25 : sc ≤ 25 → slotStride sc + 16 ≤ 65536 := fun hs => by
    have : 1 * slotStride sc ≤ cnt' * slotStride sc := Nat.mul_le_mul hlo (Nat.le_refl _)
    have := h25 hs; omega
  have hc1_24 : cnt' = 1 → 24 ≤ sc := fun hc1 => by
    subst hc1; apply Classical.byContradiction; intro hlt24
    have := slotStride_le_2032_of_le_23 (by omega : sc ≤ 23)
    omega
  obtain ⟨hbv_c, _⟩ := align4096_bv_eq (m := cnt' * slotStride sc + 16) (by omega) h1M
  have hOk_c := rootMmapParams_of_cnt (by omega) hlo hhi h1M hc_25 hc1_24
  have hadd16 : BitVec.ofNat 64 (cnt' * slotStride sc) + 16#64 =
      BitVec.ofNat 64 (cnt' * slotStride sc + 16) := (BitVec.ofNat_add _ 16).symm
  wp_steps
  wp_if hne
  · refine SepWP.join_same (pc_join := tierCGroupSizePl26.base + 1508#64)
      (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ TierCNoStorePres s sj ∧
        sj.readReg64 .x3 = 4095#64 ∧ sj.readReg64 .x4 = 4096#64 ∧
        sj.readReg64 .x20 = BitVec.ofNat 64 cnt' ∧
        sj.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sj.readReg64 .x25 = BitVec.ofNat 64 req ∧
        sj.readReg64 .x26 = BitVec.ofNat 64 (pageAlignUp (cnt' * slotStride sc + 16)) ∧
        ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x26 → r ≠ .x27 → sj.readReg64 r = s.readReg64 r) ?_ ?_
    · 
      refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
        by simp, by simpa using hx4, by simpa using hx20, by simpa using hx24,
        by simpa using hx25, ?_, ?_⟩, by sep_entail⟩
      · rw [smull_stride_cnt' hhi hshi]; simp; rw [neg_k_sub 16#64 _ _ (by decide), hadd16, hbv_c]
      · intro r r0 r1 r3 r26 r27
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ r26, State.readReg64_writeReg64_ne _ _ _ _ r27,
          State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r1,
          State.readReg64_writeReg64_ne _ _ _ _ r3]
    · intro sj hjpc hjrun ⟨hsp, hal, hpsp, hj3, hj4, hj20, hj24, hj25, hj26, hjr⟩
      have hr := tierCAllocatorVm_group_root_req_round sj sc req cnt'
        (pageAlignUp (cnt' * slotStride sc + 16)) Frame hsc hReq h1_25 hOk_c rfl
        hjpc hjrun hj3 hj4 hj20 hj24 hj25 hj26
      refine SepWP.mono hr ?_
      intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
      have hx2j : sj.readReg64 .x2 = s.readReg64 .x2 :=
        hjr _ (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨cnt_f, len, hOk, hRq, by rw [← hx2j]; exact hLen _, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
        h6, h7, fun r r0 r1 r3 r20 r25 r26 r27 =>
          (hregs r r0 r20 r25 r26).trans (hjr r r0 r1 r3 r26 r27), hPf⟩
  · refine SepWP.done rfl (by simp [hrun]) ⟨cnt', pageAlignUp (cnt' * slotStride sc + 16), hOk_c, (fun _ => by
        have hp := pageAlignUp_le (cnt' * slotStride sc + 16)
        have hm : slotStride sc ≤ cnt' * slotStride sc := by simpa using Nat.mul_le_mul_right (slotStride sc) hlo
        change req ≤ slotStride sc - 4 at hReq
        omega),
      Or.inr ⟨rfl, fun hc hx5 _ => (root_skip_x5_ne hc hx5 hne).elim⟩,
      by simp [hrun], by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩, by simpa using hx20, ?_, ?_, rfl⟩
    · rw [smull_stride_cnt' hhi hshi]; simp; rw [neg_k_sub 16#64 _ _ (by decide), hadd16, hbv_c]
    · intro r r0 r1 r3 _ _ r26 r27
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ r26, State.readReg64_writeReg64_ne _ _ _ _ r27,
        State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r1,
        State.readReg64_writeReg64_ne _ _ _ _ r3]

private theorem sc_and3_decode {x : BitVec 64} {sc : Nat} (hx : x = BitVec.ofNat 64 sc) (hsc : sc < 48) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& 3#64) = 1#32 ↔
      sc % 4 = 1) ∧
    (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 x) &&& 3#64) = 2#32 ↔ sc % 4 = 2) ∧
    (BitVec.zeroExtend 64 (BitVec.setWidth 32 x) &&& 3#64 = 0#64 ↔ sc % 4 = 0) := by
  subst hx
  revert sc
  decide +kernel

private theorem bv64_cmp_decode {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    ((BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true ↔ a ≤ b) ∧
    ((BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true ↔ a < b) := by
  simp [BitVec.ule, BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem root_blo_lt {x7 x2 : BitVec 64} {sc cnt' : Nat} (hc : cnt' ≤ 32)
    (hx7 : 38 < sc → x7 = 1#64)
    (h : (if BitVec.setWidth 32 x7 ≠ 0#32 then x2.ult (BitVec.ofNat 64 (4 * cnt'))
      else ConditionHolds CondCode.CC { c := true }) = true) : 38 < sc → x2.toNat < 4 * cnt' := by
  intro hs; rw [hx7 hs] at h
  simp only [ne_eq, show ¬ BitVec.setWidth 32 (1#64) = 0#32 by decide, not_false_eq_true, ↓reduceIte,
    BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  rw [Nat.mod_eq_of_lt (by omega)] at h; exact h

private theorem root_not_blo_ge {x7 x2 : BitVec 64} {sc cnt' : Nat} (hc : cnt' ≤ 32)
    (hx7 : 38 < sc → x7 = 1#64)
    (h : ¬ (if BitVec.setWidth 32 x7 ≠ 0#32 then x2.ult (BitVec.ofNat 64 (4 * cnt'))
      else ConditionHolds CondCode.CC { c := true }) = true) : 38 < sc → 4 * cnt' ≤ x2.toNat := by
  intro hs; rw [hx7 hs] at h
  simp only [ne_eq, show ¬ BitVec.setWidth 32 (1#64) = 0#32 by decide, not_false_eq_true, ↓reduceIte,
    BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  rw [Nat.mod_eq_of_lt (by omega)] at h; omega

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_root_size_select_core [RlpTierCHeapPlaced]
    (s : State) (sc cnt' : Nat) (Frame : SepProp) (Post : State → SepProp → Prop)
    (hsc : sc < 48) (hhi : cnt' ≤ 32) (hprod : cnt' * slotStride sc ≤ 1048575)
    (hpc : s.pc = tierCGroupSizePl26.base + 1024#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt'))
    (hx7 : 38 < sc → s.readReg64 .x7 = 1#64)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hprep : Cost.RootCntRel sc cnt' cnt' (s.readReg64 .x2) → ∀ (sm : State), sm.pc = tierCGroupSizePl26.base + 1036#64 → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → TierCNoStorePres s sm →
      (∀ r, r ≠ .x1 → sm.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64)
        sm Frame Post (fun _ => ⌜False⌝))
    (hmul : ∀ (c : Nat) (sm : State), 2 ≤ c → c ≤ 5 → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) →
      sm.pc = tierCGroupSizePl26.base + 1480#64 → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → TierCNoStorePres s sm →
      sm.readReg64 .x0 = BitVec.ofNat 64 c → sm.readReg64 .x20 = BitVec.ofNat 64 c →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sm.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64)
        sm Frame Post (fun _ => ⌜False⌝)) :
    SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64) s Frame Post
      (fun _ => ⌜False⌝) := by
  have hjoin_mul : ∀ (c : Nat) (sj : State), 2 ≤ c → c ≤ 5 → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) →
      SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1480#64)
        sj Frame
        (fun sm Pm =>
          (sm.sp = s.sp ∧ sm.spAligned = s.spAligned ∧ TierCNoStorePres s sm ∧
           sm.readReg64 .x0 = BitVec.ofNat 64 c ∧ sm.readReg64 .x20 = BitVec.ofNat 64 c ∧
           ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sm.readReg64 r = s.readReg64 r) ∧ Pm = Frame)
        (fun _ => ⌜False⌝) →
      SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64)
        sj Frame Post (fun _ => ⌜False⌝) := by
    intro c sj hclo hchi hrel h1
    refine SepWP.seq h1 ?_
    intro sm Pm hmp hmrun ⟨⟨hsp, hal, hpsp, hm0, hm20, hmr⟩, hPm⟩
    rw [hPm]; exact hmul c sm hclo hchi hrel hmp hmrun hsp hal hpsp hm0 hm20 hmr
  have hA : cnt' * slotStride sc < 2 ^ 64 := Nat.lt_of_le_of_lt hprod (by decide)
  have hd := sc_and3_decode (x := BitVec.ofNat 64 sc) rfl hsc
  have hred : (if BitVec.setWidth 32 (s.readReg64 .x7) ≠ 0#32 then
        (s.readReg64 .x2).ult (BitVec.ofNat 64 (4 * cnt'))
      else ConditionHolds CondCode.CC { c := true }) = true →
      ∀ c, c = Cost.reduceCnt sc cnt' → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) := fun h c hc =>
    Cost.rootCntRel_reduce hc (root_blo_lt hhi hx7 h)
  wp_steps
  wp_if hblo
  · wp_steps
    wp_if heq1
    · wp_steps
      wp_if hls1
      · have hm := hd.1.mp heq1
        have hP := (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 32768) hA (by decide)).1.mp hls1
        have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
        exact hprep hrel _ (by rfl) (by simp [hrun]) (by simp)
          (by simp [State.spAligned]) ⟨psp_rfl, rfl, rfl⟩ fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
      · have hm := hd.1.mp heq1
        have hP := (not_congr (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 32768) hA (by decide)).1).mp hls1
        have hrel := hred hblo 2 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
        refine hjoin_mul 2 _ (by omega) (by omega) hrel ?_
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
          by simp, by simp, fun r h0 h1 h20 => by
            simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
              State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
    · wp_steps
      wp_if heq2
      · wp_steps
        wp_if hls2
        · have hm := hd.2.1.mp heq2
          have hP := (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 16384) hA (by decide)).1.mp hls2
          have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
          exact hprep hrel _ (by rfl) (by simp [hrun]) (by simp)
            (by simp [State.spAligned]) ⟨psp_rfl, rfl, rfl⟩ fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
        · have hm := hd.2.1.mp heq2
          have hP := (not_congr (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 16384) hA (by decide)).1).mp hls2
          have hrel := hred hblo 3 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
          refine hjoin_mul 3 _ (by omega) (by omega) hrel ?_
          wp_steps
          refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
            by simp, by simp, fun r h0 h1 h20 => by
              simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
                State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
      · wp_steps
        wp_if hcbnz
        · have hm1 := (not_congr hd.1).mp heq1
          have hm2 := (not_congr hd.2.1).mp heq2
          have hm0 := (not_congr hd.2.2).mp hcbnz
          have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
          exact hprep hrel _ (by rfl) (by simp [hrun]) (by simp)
            (by simp [State.spAligned]) ⟨psp_rfl, rfl, rfl⟩ fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
        · wp_steps
          wp_if hhi3
          · have hm := hd.2.2.mp hcbnz
            have hP := (bv64_cmp_decode (a := 32768) (b := cnt' * slotStride sc) (by decide) hA).2.mp hhi3
            have hrel := hred hblo 3 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
            refine hjoin_mul 3 _ (by omega) (by omega) hrel ?_
            wp_steps
            refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
              by simp, by simp, fun r h0 h1 h20 => by
                simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
                  State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
          · wp_steps
            wp_if hls3
            · have hm := hd.2.2.mp hcbnz
              have hP := (not_congr (bv64_cmp_decode (a := 32768) (b := cnt' * slotStride sc) (by decide) hA).2).mp hhi3
              have hQ := (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 8192) hA (by decide)).1.mp hls3
              have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
              exact hprep hrel _ (by rfl) (by simp [hrun]) (by simp)
                (by simp [State.spAligned]) ⟨psp_rfl, rfl, rfl⟩ fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
            · have hm := hd.2.2.mp hcbnz
              have hP := (not_congr (bv64_cmp_decode (a := 32768) (b := cnt' * slotStride sc) (by decide) hA).2).mp hhi3
              have hQ := (not_congr (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 8192) hA (by decide)).1).mp hls3
              have hrel := hred hblo 5 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
              refine hjoin_mul 5 _ (by omega) (by omega) hrel ?_
              wp_steps
              refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
                by simp, by simp, fun r h0 h1 h20 => by
                  simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
                    State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
  · exact hprep (Cost.rootCntRel_keep (root_not_blo_ge hhi hx7 hblo)) _ (by rfl) (by simp [hrun]) (by simp)
      (by simp [State.spAligned]) ⟨psp_rfl, rfl, rfl⟩ fun r _ => by simp

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_root_size_select [RlpTierCHeapPlaced]
    (s : State) (sc req cnt' : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hlo : 1 ≤ cnt') (hhi : cnt' ≤ 32)
    (hgt2048 : 2048 < cnt' * slotStride sc + 16)
    (hprod : cnt' * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536)
    (hpc : s.pc = tierCGroupSizePl26.base + 1024#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt'))
    (hx7 : 38 < sc → s.readReg64 .x7 = 1#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∃ c, Cost.RootCntRel sc cnt' c (s.readReg64 .x2) ∧
          Cost.RootLenOk sc c len (s.readReg64 .x2) (s.readReg64 .x5)) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        TierCNoStorePres s sf ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  let Post : State → SepProp → Prop := fun sf P_f =>
    ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∃ c, Cost.RootCntRel sc cnt' c (s.readReg64 .x2) ∧
          Cost.RootLenOk sc c len (s.readReg64 .x2) (s.readReg64 .x5)) ∧
      sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
      TierCNoStorePres s sf ∧
      sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
      sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 →
        sf.readReg64 r = s.readReg64 r) ∧
      P_f = Frame
  have hprep : Cost.RootCntRel sc cnt' cnt' (s.readReg64 .x2) → ∀ (sm : State), sm.pc = tierCGroupSizePl26.base + 1036#64 → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → TierCNoStorePres s sm →
      (∀ r, r ≠ .x1 → sm.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64)
        sm Frame Post (fun _ => ⌜False⌝) := by
    intro hrel sm hmp hmrun hsp hal hpsp hmr
    refine SepWP.mono (tierCAllocatorVm_group_root_mmap_prep sm sc req cnt' Frame hsc hReq
      hlo hhi hgt2048 hprod h25 hmp hmrun (by rw [hmr .x4 (by decide), hx4])
      (by rw [hmr .x20 (by decide), hx20]) (by rw [hmr .x24 (by decide), hx24])
      (by rw [hmr .x25 (by decide), hx25]) (by rw [hmr .x27 (by decide), hx27])) ?_
    intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
    refine ⟨cnt_f, len, hOk, hRq, ⟨cnt', hrel, ?_⟩, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
      h6, h7, fun r r0 r1 r3 r20 r25 r26 r27 =>
        (hregs r r0 r1 r3 r20 r25 r26 r27).trans (hmr r r1), hPf⟩
    rw [← hmr .x2 (by decide), ← hmr .x5 (by decide)]; exact hLen
  have hmul : ∀ (c : Nat) (sm : State), 2 ≤ c → c ≤ 5 → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) →
      sm.pc = tierCGroupSizePl26.base + 1480#64 → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → TierCNoStorePres s sm →
      sm.readReg64 .x0 = BitVec.ofNat 64 c → sm.readReg64 .x20 = BitVec.ofNat 64 c →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sm.readReg64 r = s.readReg64 r) →
      SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64)
        sm Frame Post (fun _ => ⌜False⌝) := by
    intro c sm hclo hchi hrel hmp hmrun hsp hal hpsp hm0 hm20 hmr
    refine SepWP.mono (tierCAllocatorVm_group_root_cnt_mul sm sc req c Frame hsc hReq hclo hchi
      hmp hmrun hm0 (by rw [hmr .x4 (by decide) (by decide) (by decide), hx4]) hm20
      (by rw [hmr .x24 (by decide) (by decide) (by decide), hx24])
      (by rw [hmr .x25 (by decide) (by decide) (by decide), hx25])) ?_
    intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
    refine ⟨cnt_f, len, hOk, hRq, ⟨c, hrel, ?_⟩, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
      h6, h7, fun r r0 r1 r3 r20 r25 r26 _ =>
        (hregs r r0 r3 r20 r25 r26).trans (hmr r r0 r1 r20), hPf⟩
    rw [← hmr .x2 (by decide) (by decide) (by decide)]; exact hLen _
  exact tierCAllocatorVm_group_root_size_select_core s sc cnt' Frame Post hsc hhi hprod hpc hrun hx0 hx4 hx6 hx7 hx21 hprep hmul


end CaseStudies.AlloyRlp.Proofs
