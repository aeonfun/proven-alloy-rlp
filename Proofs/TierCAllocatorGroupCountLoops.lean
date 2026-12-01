module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotReuseComplete
import VerifiedLibraries.Mallocng.Proofs.Cost.RootLen

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupCountMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupCount 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [776 → 816]

private theorem asr32_cnt_half {cnt : Nat} (hhi : cnt ≤ 32) :
    BitVec.setWidth 64 (BitVec.sshiftRight (BitVec.setWidth 32 (BitVec.ofNat 64 cnt)) 1) =
      BitVec.ofNat 64 (cnt / 2) := by
  have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 cnt) = BitVec.ofNat 32 cnt := by bv_omega
  have h2 : BitVec.sshiftRight (BitVec.ofNat 32 cnt) 1 = BitVec.ushiftRight (BitVec.ofNat 32 cnt) 1 := by
    have hlt : (BitVec.ofNat 32 cnt).ult (1#32 <<< 31) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change cnt % (2 ^ 32) < 2 ^ 31
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    revert hlt; bv_robdd
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change ((cnt % (2 ^ 32)) >>> 1) % (2 ^ 64) = (cnt / 2) % (2 ^ 64)
  rw [Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega

private theorem smull_stride_cnt {cnt stride : Nat} (hhi : cnt ≤ 32) (hshi : stride ≤ 131056) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 stride)) *
      BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt)) =
      BitVec.ofNat 64 (cnt * stride) := by
  have hs : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 stride)) =
      BitVec.ofNat 64 stride := by
    have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 stride) = BitVec.ofNat 32 stride := by bv_omega
    have hlt : (BitVec.ofNat 32 stride).ult (1#32 <<< 31) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change stride % (2 ^ 32) < 2 ^ 31
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hse : (BitVec.ofNat 32 stride).signExtend 64 = (BitVec.ofNat 32 stride).zeroExtend 64 := by
      revert hlt; bv_robdd
    rw [h1, hse]; bv_omega
  have hc : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt)) =
      BitVec.ofNat 64 cnt := by
    have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 cnt) = BitVec.ofNat 32 cnt := by bv_omega
    have hlt : (BitVec.ofNat 32 cnt).ult (1#32 <<< 31) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change cnt % (2 ^ 32) < 2 ^ 31
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hse : (BitVec.ofNat 32 cnt).signExtend 64 = (BitVec.ofNat 32 cnt).zeroExtend 64 := by
      revert hlt; bv_robdd
    rw [h1, hse]; bv_omega
  rw [hs, hc, Nat.mul_comm]; exact (BitVec.ofNat_mul stride cnt).symm

private theorem sext_lsl2_cnt {cnt : Nat} (hhi : cnt ≤ 32) :
    BitVec.signExtend 64
        (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt)) <<< 2)) =
      BitVec.ofNat 64 (4 * cnt) := by
  have hlt : (BitVec.ofNat 64 cnt).ult 33#64 = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    change cnt % (2 ^ 64) < 33
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsh : BitVec.ofNat 64 (4 * cnt) = (BitVec.ofNat 64 cnt) <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    change (4 * cnt) % (2 ^ 64) = ((cnt % (2 ^ 64)) <<< 2) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : cnt < 2 ^ 64), Nat.shiftLeft_eq]
    congr 1; omega
  rw [hsh]; revert hlt; bv_robdd

private theorem ofNat64_lsb_iff {cnt : Nat} :
    (BitVec.ofNat 64 cnt).getLsbD 0 = true ↔ cnt % 2 = 1 := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  simp only [show (0 : Nat) < 64 by decide, decide_true, Bool.true_and, decide_eq_true_eq]

private theorem ult_4cnt_iff {cnt : Nat} (hhi : cnt ≤ 32) (u : BitVec 64) :
    u.ult (BitVec.signExtend 64
        (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt)) <<< 2))) =
      true ↔ u.toNat < 4 * cnt := by
  rw [sext_lsl2_cnt hhi, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem zext8_shl2_ule_iff (b : BitVec 8) (u : BitVec 64) :
    (BitVec.zeroExtend 64 b <<< 2).ule u = true ↔ 4 * b.toNat ≤ u.toNat := by
  have hb := b.isLt
  have h : (BitVec.zeroExtend 64 b <<< 2).toNat = 4 * b.toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.ule, decide_eq_true_eq, h]

theorem tierCAllocatorVm_group_usage_loop [RlpTierCHeapPlaced] :
    ∀ (cnt : Nat) (s : State) (useOld : BitVec 64) (Frame : SepProp),
      1 ≤ cnt → cnt ≤ 32 →
      s.pc = tierCGroupCountPl26.base + 780#64 → s.status = .Running →
      s.readReg64 .x20 = BitVec.ofNat 64 cnt →
      s.readReg64 .x2 = useOld →
      SepWP (tierCGroupCountPC26.rebase tierCGroupCountPl26.base (fun _ => none)) (tierCGroupCountPl26.base + 808#64) s Frame
        (fun sf P_f => ∃ cnt1, 1 ≤ cnt1 ∧ cnt1 ≤ cnt ∧
          (∀ f, cnt < 2 ^ f → cnt1 = Cost.halveUsage f useOld.toNat cnt) ∧
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
          sf.readReg64 .x1 = 1048575#64 ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 cnt1 ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = Frame)
        (fun _ => ⌜False⌝) := by
  intro cnt
  induction cnt using Nat.strongRecOn with
  | ind cnt ih =>
    intro s useOld Frame hlo hhi hpc hrun hx20 hx2

    wp_steps
    wp_if hodd
    · have hfix : ∀ f, cnt < 2 ^ f → cnt = Cost.halveUsage f useOld.toNat cnt := by
        have hodd' : cnt % 2 = 1 := ofNat64_lsb_iff.mp hodd
        intro f _; cases f with
        | zero => rfl
        | succ f => simp only [Cost.halveUsage]; split <;> first | omega | rfl
      wp_steps
      refine SepWP.done rfl (by simp [hrun]) ⟨cnt, hlo, Nat.le_refl _, hfix, by simp [hrun],
        by simp, by simp [State.spAligned], psp_rfl, rfl, rfl, by simp, by simpa using hx20, ?_, rfl⟩
      intro r _ h1 _
      simp only [State.readReg64_setPC, State.readReg64_writeReg64_ne _ _ _ _ h1]
    · have hge2 : 2 ≤ cnt := by
        apply Classical.byContradiction; intro hlt
        have hc1 : cnt = 1 := by omega
        subst hc1; exact hodd rfl
      wp_steps
      wp_if hcmp
      · have hcmpN : useOld.toNat < 4 * cnt := (ult_4cnt_iff hhi useOld).mp hcmp
        have hev : cnt % 2 = 0 := by have := mt ofNat64_lsb_iff.mpr hodd; omega
        refine SepWP.join_same (pc_join := tierCGroupCountPl26.base + 780#64)
          (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ PureStatePres s sj ∧ sj.mem = s.mem ∧ sj.physMemAvail = s.physMemAvail ∧
            sj.readReg64 .x20 = BitVec.ofNat 64 (cnt / 2) ∧ sj.readReg64 .x2 = useOld ∧
            ∀ r, r ≠ .x0 → r ≠ .x20 → sj.readReg64 r = s.readReg64 r) ?_ ?_
        ·
          wp_steps
          refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
            by simpa using asr32_cnt_half hhi, by simpa using hx2, ?_⟩, by sep_entail⟩
          intro r hr0 hr20
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr20,
            State.readReg64_writeReg64_ne _ _ _ _ hr0]
        · intro sj hjpc hjrun ⟨hjsp, hjal, hjpsp, hjmem, hjphys, hj20, hj2, hjr⟩
          have hstep := ih (cnt / 2) (by omega) sj useOld Frame (by omega) (by omega)
            hjpc hjrun hj20 hj2

          refine SepWP.mono hstep ?_
          intro sf P_f _ _ ⟨cnt1, hc1lo, hc1hi, hhalf, h1, h2, h3, hpsp2, hmem2, hphys2, h6, h7, hregs, hPf⟩
          refine ⟨cnt1, hc1lo, by omega, ?_, h1, h2.trans hjsp, h3.trans hjal,
            hjpsp.trans hpsp2, hmem2.trans hjmem, hphys2.trans hjphys, h6, h7, ?_, hPf⟩
          · intro f hf
            cases f with
            | zero => rw [Nat.pow_zero] at hf; omega
            | succ f =>
              simp only [Cost.halveUsage]; split
              · exact hhalf f (by rw [Nat.pow_succ] at hf; omega)
              · omega
          · intro r hr0 hr1 hr20; exact (hregs r hr0 hr1 hr20).trans (hjr r hr0 hr20)
      · have hcmpN : 4 * cnt ≤ useOld.toNat := by
          have := mt (ult_4cnt_iff hhi useOld).mpr hcmp; omega
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨cnt, hlo, Nat.le_refl _,
          fun f _ => (Cost.halveUsage_of_le f _ _ hcmpN).symm, by simp [hrun],
          by simp, by simp [State.spAligned], psp_rfl, rfl, rfl, by simp, by simpa using hx20, ?_, rfl⟩
        intro r hr0 hr1 _
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr1,
          State.readReg64_writeReg64_ne _ _ _ _ hr0]

theorem tierCAllocatorVm_group_size_loop [RlpTierCHeapPlaced] :
    ∀ (cnt : Nat) (s : State) (stride : Nat) (Frame : SepProp),
      1 ≤ cnt → cnt ≤ 32 → 16 ≤ stride → stride ≤ 131056 →
      s.pc = tierCGroupCountPl26.base + 808#64 → s.status = .Running →
      s.readReg64 .x20 = BitVec.ofNat 64 cnt →
      s.readReg64 .x27 = BitVec.ofNat 64 stride →
      s.readReg64 .x1 = 1048575#64 →
      SepWP (tierCGroupCountPC26.rebase tierCGroupCountPl26.base (fun _ => none)) (tierCGroupCountPl26.base + 820#64) s Frame
        (fun sf P_f => ∃ cnt2, 1 ≤ cnt2 ∧ cnt2 ≤ cnt ∧ cnt2 * stride ≤ 1048575 ∧
          (∀ f, cnt < 2 ^ f → cnt2 = Cost.halveSize f stride cnt) ∧
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 cnt2 ∧
          (∀ r, r ≠ .x0 → r ≠ .x20 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = Frame)
        (fun _ => ⌜False⌝) := by
  intro cnt
  induction cnt using Nat.strongRecOn with
  | ind cnt ih =>
    intro s stride Frame hlo hhi hslo hshi hpc hrun hx20 hx27 hx1
    have hprod_bd : cnt * stride ≤ 32 * 131056 := Nat.mul_le_mul hhi hshi

    wp_steps
    wp_if hgt
    · rw [smull_stride_cnt hhi hshi, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hgt
      change 1048575 < (cnt * stride) % (2 ^ 64) at hgt
      rw [Nat.mod_eq_of_lt (by omega)] at hgt
      have hge2 : 2 ≤ cnt := by
        apply Classical.byContradiction; intro hlt
        have hc1 : cnt = 1 := by omega
        subst hc1; omega
      refine SepWP.join_same (pc_join := tierCGroupCountPl26.base + 808#64)
        (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ PureStatePres s sj ∧ sj.mem = s.mem ∧ sj.physMemAvail = s.physMemAvail ∧
          sj.readReg64 .x20 = BitVec.ofNat 64 (cnt / 2) ∧
          sj.readReg64 .x27 = BitVec.ofNat 64 stride ∧ sj.readReg64 .x1 = 1048575#64 ∧
          ∀ r, r ≠ .x0 → r ≠ .x20 → sj.readReg64 r = s.readReg64 r) ?_ ?_
      ·
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
          by simpa using asr32_cnt_half hhi, by simpa using hx27, by simpa using hx1, ?_⟩,
          by sep_entail⟩
        intro r hr0 hr20
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr20,
          State.readReg64_writeReg64_ne _ _ _ _ hr0]
      · intro sj hjpc hjrun ⟨hjsp, hjal, hjpsp, hjmem, hjphys, hj20, hj27, hj1, hjr⟩
        have hstep := ih (cnt / 2) (by omega) sj stride Frame (by omega) (by omega) hslo hshi
          hjpc hjrun hj20 hj27 hj1

        refine SepWP.mono hstep ?_
        intro sf P_f _ _ ⟨cnt2, hc2lo, hc2hi, hprod, hhalf, h1, h2, h3, hpsp2, hmem2, hphys2, h6, hregs, hPf⟩
        refine ⟨cnt2, hc2lo, by omega, hprod, ?_, h1, h2.trans hjsp, h3.trans hjal,
          hjpsp.trans hpsp2, hmem2.trans hjmem, hphys2.trans hjphys, h6, ?_, hPf⟩
        · have hcomm : stride * cnt = cnt * stride := Nat.mul_comm _ _
          intro f hf
          cases f with
          | zero => rw [Nat.pow_zero] at hf; omega
          | succ f =>
            simp only [Cost.halveSize]; split
            · exact hhalf f (by rw [Nat.pow_succ] at hf; omega)
            · omega
        · intro r hr0 hr20; exact (hregs r hr0 hr20).trans (hjr r hr0 hr20)
    · rw [smull_stride_cnt hhi hshi, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hgt
      change ¬ (1048575 < (cnt * stride) % (2 ^ 64)) at hgt
      rw [Nat.mod_eq_of_lt (by omega)] at hgt
      have hfix : ∀ f, cnt < 2 ^ f → cnt = Cost.halveSize f stride cnt := by
        have hcomm : stride * cnt = cnt * stride := Nat.mul_comm _ _
        intro f _; cases f with
        | zero => rfl
        | succ f => simp only [Cost.halveSize]; split <;> first | omega | rfl
      refine SepWP.done rfl (by simp [hrun]) ⟨cnt, hlo, Nat.le_refl _, by omega, hfix,
        by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, rfl, rfl, by simpa using hx20, ?_, rfl⟩
      intro r hr0 _
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr0]

end CaseStudies.AlloyRlp.Proofs
