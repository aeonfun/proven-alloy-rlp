/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootCore

public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage4

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact process, memory and physical-capacity preservation by arithmetic-only blocks. -/
structure TierCNoStorePres (s sf : State) : Prop where
  pure : PureStatePres s sf
  mem : sf.mem = s.mem
  phys : sf.physMemAvail = s.physMemAvail

theorem TierCNoStorePres.trans {s sm sf : State}
    (h : TierCNoStorePres s sm) (h' : TierCNoStorePres sm sf) : TierCNoStorePres s sf :=
  ⟨h.pure.trans h'.pure, h'.mem.trans h.mem, h'.phys.trans h.phys⟩

abbrev tierCGroupSizeMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupSize 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [1024 → 1080, 1392 → 1580]

private theorem cnt_ult_33' {cnt : Nat} (hhi : cnt ≤ 32) :
    (BitVec.ofNat 64 cnt).ult 33#64 = true := by
  rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
  change cnt % (2 ^ 64) < 33
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem cnt32_bit30_false {cnt : Nat} (hhi : cnt ≤ 32) :
    (BitVec.ofNat 32 cnt)[30] = false := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
  change Nat.testBit (cnt % (2 ^ 32)) 30 = false
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Nat.testBit_lt_two_pow (by omega)

private theorem lsl1_and_m32_eq {cnt : Nat} (hhi : cnt ≤ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 cnt <<< 1) &&& 4294967295#64 = BitVec.ofNat 64 (2 * cnt) := by
  have h1 : BitVec.setWidth 64 (BitVec.ofNat 32 cnt <<< 1) = (BitVec.ofNat 64 cnt) <<< 1 := by
    have hw : BitVec.ofNat 32 cnt = BitVec.setWidth 32 (BitVec.ofNat 64 cnt) := by bv_omega
    have hlt := cnt_ult_33' hhi
    rw [hw]; revert hlt; bv_robdd
  have hsh : BitVec.ofNat 64 (2 * cnt) = (BitVec.ofNat 64 cnt) <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    change (2 * cnt) % (2 ^ 64) = ((cnt % (2 ^ 64)) <<< 1) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), Nat.shiftLeft_eq]
    congr 1; omega
  have hlt := cnt_ult_33' hhi
  rw [h1, hsh]; revert hlt; bv_robdd

private theorem mul_stride_cnt_eq' {cnt stride : Nat} :
    BitVec.ofNat 64 stride * BitVec.ofNat 64 cnt = BitVec.ofNat 64 (cnt * stride) := by
  rw [Nat.mul_comm]; exact (BitVec.ofNat_mul stride cnt).symm

private theorem root_small5_check :
    ((List.range 26).all fun sc => 5 * slotStride sc + 16 ≤ 65536) = true := by decide +kernel

theorem tierCAllocatorVm_group_root_req_round [RlpTierCHeapPlaced]
    (s : State) (sc req cnt_cur len_cur : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (h25_stride : sc ≤ 25 → slotStride sc + 16 ≤ 65536)
    (hCur : RootMmapParamsOk sc cnt_cur len_cur)
    (hCurLen : len_cur = pageAlignUp (cnt_cur * slotStride sc + 16))
    (hpc : s.pc = tierCGroupSizePl26.base + 1508#64) (hrun : s.status = .Running)
    (hx3 : s.readReg64 .x3 = 4095#64) (hx4 : s.readReg64 .x4 = 4096#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt_cur)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 len_cur) :
    SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∀ x5, Cost.RootLenOk sc cnt_cur len (s.readReg64 .x2) x5) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        TierCNoStorePres s sf ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  have ⟨hslo, hshi⟩ := slotStride_bounds_48 hsc
  have hreq_hi : req + 20 ≤ slotStride sc + 16 := by
    unfold nominalSlotCap slotStride at *; omega
  obtain ⟨hbv_req, h4096_req, hdvd_req, hle1M_req, hle64_req⟩ :=
    align4096_bv_eq (m := req + 20) (by omega) (by omega)
  have hge_req := pageAlignUp_le (req + 20)
  have hlt_req := pageAlignUp_lt (req + 20)
  have h4_req : 0 < pageAlignUp (req + 20) / 4096 := Nat.div_pos h4096_req (by omega)
  have hCurReq : cnt_cur = 1 → req + 20 ≤ len_cur := by
    intro hc
    have hp := pageAlignUp_le (cnt_cur * slotStride sc + 16)
    rw [← hCurLen] at hp
    rw [hc] at hp
    omega
  have hcap_req :
      12 + 1 * (if (1 : Nat) - 1 == 0 && 0 < pageAlignUp (req + 20) / 4096
        then pageAlignUp (req + 20) - 16 else slotStride sc) < pageAlignUp (req + 20) := by
    simp only [Nat.sub_self, beq_self_eq_true, Bool.true_and, decide_eq_true h4_req, ↓reduceIte]
    omega
  have hr20 : BitVec.ofNat 64 req + 20#64 = BitVec.ofNat 64 (req + 20) := (BitVec.ofNat_add req 20).symm
  have hx25_eq : ∀ (c_neg : BitVec 64), c_neg + 20#64 = 0#64 →
      ((c_neg - BitVec.ofNat 64 req) &&& 4095#64) + BitVec.ofNat 64 (req + 20) =
        BitVec.ofNat 64 (pageAlignUp (req + 20)) := fun c_neg hc => by
    rw [neg_k_sub 20#64 _ _ hc, hr20, hbv_req]
  have hx0_nat : (BitVec.ofNat 64 (slotStride sc) + 16#64).toNat = slotStride sc + 16 := by
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  wp_steps
  wp_if hlo1
  · have hlt_str : pageAlignUp (req + 20) < slotStride sc + 16 := by
      rw [hx25_eq _ (by decide), BitVec.ult, decide_eq_true_eq, hx0_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pageAlignUp (req + 20) < 2 ^ 64)] at hlo1
      exact hlo1
    have hOk1 : RootMmapParamsOk sc 1 (pageAlignUp (req + 20)) :=
      ⟨by omega, by omega, h4096_req, hdvd_req, hle1M_req,
       fun hs => hle64_req (by have := h25_stride hs; omega),
       fun _ => Or.inl (by omega), hcap_req⟩
    have hLen1 : ∀ x5, Cost.RootLenOk sc cnt_cur (pageAlignUp (req + 20)) (s.readReg64 .x2) x5 :=
      fun _ => Or.inl (by have := pageAlignUp_le (slotStride sc + 16); omega)
    wp_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨1, pageAlignUp (req + 20), hOk1, (fun _ => hge_req), hLen1,
      by simp [hrun], by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩, by simp, ?_, ?_, rfl⟩
    · simp; rw [neg_k_sub 20#64 _ _ (by decide), hr20, hbv_req]
    · intro r h0 h20 h25 h26
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h26,
        State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]
  · have hge_str : slotStride sc + 16 ≤ pageAlignUp (req + 20) := by
      rw [hx25_eq _ (by decide), BitVec.ult, decide_eq_true_eq, hx0_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pageAlignUp (req + 20) < 2 ^ 64)] at hlo1
      omega
    wp_steps
    wp_if hlo2
    · have hlt16k : pageAlignUp (req + 20) < 16384 := by
        rw [hx25_eq _ (by decide)] at hlo2
        have h16k : ∀ (rhs : BitVec 64), rhs.toNat = 16384 →
            ((BitVec.ofNat 64 (pageAlignUp (req + 20))).ult rhs = true) →
            pageAlignUp (req + 20) < 16384 := fun rhs hrhs hn => by
          rw [BitVec.ult, decide_eq_true_eq, hrhs, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pageAlignUp (req + 20) < 2 ^ 64)] at hn
          exact hn
        exact h16k _ (by decide) hlo2
      have hLenCur : ∀ x5, Cost.RootLenOk sc cnt_cur len_cur (s.readReg64 .x2) x5 :=
        fun _ => Or.inr ⟨hCurLen, fun _ _ h => absurd h (by omega)⟩
      refine SepWP.done rfl (by simp [hrun]) ⟨cnt_cur, len_cur, hCur, hCurReq, hLenCur,
        by simp [hrun], by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
        by simpa using hx20, by simpa using hx26, ?_, rfl⟩
      intro r h0 _ h25 _
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]
    · have hge16k : 16384 ≤ pageAlignUp (req + 20) := by
        rw [hx25_eq _ (by decide)] at hlo2
        have h16k : ∀ (rhs : BitVec 64), rhs.toNat = 16384 →
            ¬ ((BitVec.ofNat 64 (pageAlignUp (req + 20))).ult rhs = true) →
            16384 ≤ pageAlignUp (req + 20) := fun rhs hrhs hn => by
          rw [BitVec.ult, decide_eq_true_eq, hrhs, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pageAlignUp (req + 20) < 2 ^ 64)] at hn
          omega
        exact h16k _ (by decide) hlo2
      have hsc24 : 24 ≤ sc := by
        apply Classical.byContradiction; intro hlt24
        have := slotStride_le_2336_of_le_24 (by omega : sc ≤ 24)
        omega
      have hAlignEq : pageAlignUp (req + 20) = pageAlignUp (slotStride sc + 16) := by
        obtain ⟨qr, hqr⟩ := hdvd_req
        obtain ⟨qs, hqs⟩ := pageAlignUp_dvd (slotStride sc + 16)
        have hle_s := pageAlignUp_le (slotStride sc + 16)
        have hlt_s := pageAlignUp_lt (slotStride sc + 16)
        omega
      have hOk2 : RootMmapParamsOk sc 1 (pageAlignUp (req + 20)) :=
        ⟨by omega, by omega, h4096_req, hdvd_req, hle1M_req,
         fun hs => hle64_req (by have := h25_stride hs; omega),
         fun _ => Or.inr ⟨hsc24, hAlignEq⟩, hcap_req⟩
      wp_steps
      have hhi_cur : cnt_cur ≤ 32 := hCur.2.1
      have hw20 : BitVec.setWidth 64 (BitVec.ofNat 32 cnt_cur) = BitVec.ofNat 64 cnt_cur := by bv_omega
      have hc30 := cnt32_bit30_false hhi_cur
      have hlsl1 := lsl1_and_m32_eq hhi_cur
      by_cases hcond : (BitVec.ofNat 64 (2 * cnt_cur)).ule (s.readReg64 (Reg.gpr 2#5)) = true
      · have hLenCur : ∀ x5, Cost.RootLenOk sc cnt_cur len_cur (s.readReg64 .x2) x5 :=
          fun _ => Or.inr ⟨hCurLen, fun _ _ _ => hcond⟩
        refine SepWP.done rfl (by simp [hrun]) ⟨cnt_cur, len_cur, hCur, hCurReq, hLenCur,
          by simp [hrun], by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
        · simp [hc30, hlsl1, hcond, hw20]
        · simp [hc30, hlsl1, hcond, hCurLen]
        · intro r h0 h20 h25 h26
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h26,
            State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]
      · have hLen2 : ∀ x5, Cost.RootLenOk sc cnt_cur (pageAlignUp (req + 20)) (s.readReg64 .x2) x5 :=
          fun _ => Or.inl (Nat.le_of_eq hAlignEq)
        refine SepWP.done rfl (by simp [hrun]) ⟨1, pageAlignUp (req + 20), hOk2, (fun _ => hge_req), hLen2,
          by simp [hrun], by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
        · simp [hc30, hlsl1, hcond]
        · simp [hc30, hlsl1, hcond]; rw [neg_k_sub 20#64 _ _ (by decide), hr20, hbv_req]
        · intro r h0 h20 h25 h26
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h26,
            State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]

theorem tierCAllocatorVm_group_root_cnt_mul [RlpTierCHeapPlaced]
    (s : State) (sc req c : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hclo : 2 ≤ c) (hchi : c ≤ 5)
    (hpc : s.pc = tierCGroupSizePl26.base + 1480#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 c) (hx4 : s.readReg64 .x4 = 4096#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 c)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req) :
    SepWP (tierCGroupSizePC26.rebase tierCGroupSizePl26.base (fun _ => none)) (tierCGroupSizePl26.base + 1084#64) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∀ x5, Cost.RootLenOk sc c len (s.readReg64 .x2) x5) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        TierCNoStorePres s sf ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  have ⟨hslo, hshi⟩ := slotStride_bounds_48 hsc
  have h5_25 : sc ≤ 25 → 5 * slotStride sc + 16 ≤ 65536 := fun hs => by
    simpa [decide_eq_true_eq] using List.all_eq_true.mp root_small5_check sc (List.mem_range.mpr (by omega))
  have hc_25 : sc ≤ 25 → c * slotStride sc + 16 ≤ 65536 := fun hs => by
    have : c * slotStride sc ≤ 5 * slotStride sc := Nat.mul_le_mul_right _ hchi
    have := h5_25 hs; omega
  have h1_25 : sc ≤ 25 → slotStride sc + 16 ≤ 65536 := fun hs => by have := h5_25 hs; omega
  have h1M : c * slotStride sc + 16 ≤ 1048576 := by
    have : c * slotStride sc ≤ 5 * 131056 := Nat.mul_le_mul hchi hshi; omega
  obtain ⟨hbv_c, _⟩ := align4096_bv_eq (m := c * slotStride sc + 16) (by omega) h1M
  have hOk_c := rootMmapParams_of_cnt (by omega) (by omega) (by omega) h1M hc_25 (by omega)
  have hadd16 : BitVec.ofNat 64 (c * slotStride sc) + 16#64 =
      BitVec.ofNat 64 (c * slotStride sc + 16) := (BitVec.ofNat_add _ 16).symm
  refine SepWP.join_same (pc_join := tierCGroupSizePl26.base + 1508#64)
    (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ TierCNoStorePres s sj ∧
      sj.readReg64 .x3 = 4095#64 ∧ sj.readReg64 .x4 = 4096#64 ∧
      sj.readReg64 .x20 = BitVec.ofNat 64 c ∧
      sj.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
      sj.readReg64 .x25 = BitVec.ofNat 64 req ∧
      sj.readReg64 .x26 = BitVec.ofNat 64 (pageAlignUp (c * slotStride sc + 16)) ∧
      ∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x26 → sj.readReg64 r = s.readReg64 r) ?_ ?_
  ·
    wp_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], ⟨psp_rfl, rfl, rfl⟩,
      by simp, by simpa using hx4, by simpa using hx20, by simpa using hx24,
      by simpa using hx25, ?_, ?_⟩, by sep_entail⟩
    · rw [mul_stride_cnt_eq']; simp; rw [neg_k_sub 16#64 _ _ (by decide), hadd16, hbv_c]
    · intro r h0 h3 h26
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ h26, State.readReg64_writeReg64_ne _ _ _ _ h0,
        State.readReg64_writeReg64_ne _ _ _ _ h3]
  · intro sj hjpc hjrun ⟨hsp, hal, hpsp, hj3, hj4, hj20, hj24, hj25, hj26, hjr⟩
    have hr := tierCAllocatorVm_group_root_req_round sj sc req c
      (pageAlignUp (c * slotStride sc + 16)) Frame hsc hReq h1_25 hOk_c rfl
      hjpc hjrun hj3 hj4 hj20 hj24 hj25 hj26
    refine SepWP.mono hr ?_
    intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
    have hx2j : sj.readReg64 .x2 = s.readReg64 .x2 := hjr _ (by decide) (by decide) (by decide)
    exact ⟨cnt_f, len, hOk, hRq, by rw [← hx2j]; exact hLen, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
      h6, h7, fun r r0 r3 r20 r25 r26 => (hregs r r0 r20 r25 r26).trans (hjr r r0 r3 r26), hPf⟩


end CaseStudies.AlloyRlp.Proofs
