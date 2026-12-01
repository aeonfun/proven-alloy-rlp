module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotGroupMeta
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Both real count-halving loops terminate by decreasing the actual
positive count. Their results equal the original cost model exactly and
retain physical/permission equality and every caller frame byte. -/

theorem raw_slot_count_loop1 [RlpRawPlaced] :
    ∀ (cnt : Nat) (s : State) (useOld : BitVec 64) (Frame : SepProp),
      1 ≤ cnt → cnt ≤ 32 →
      s.pc = rawPl26.base + allocSlotOff_cnt1 → s.status = .Running →
      s.readReg64 .x20 = BitVec.ofNat 64 cnt →
      s.readReg64 .x2 = useOld →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_cnt2) s Frame
        (fun sf P_f => ∃ cnt1, 1 ≤ cnt1 ∧ cnt1 ≤ cnt ∧
          (∀ f, cnt < 2 ^ f → cnt1 = Cost.halveUsage f useOld.toNat cnt) ∧
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          sf.readReg64 .x1 = 1048575#64 ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 cnt1 ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = Frame)
        (fun _ => ⌜False⌝) := by
  intro cnt
  induction cnt using Nat.strongRecOn with
  | ind cnt ih =>
    intro s useOld Frame hlo hhi hpc hrun hx20 hx2
    have hfour :
        BitVec.signExtend 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt)) <<< 2)) =
        BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 cnt) <<< 2) := by bv_bits
    have hcmpIff := ult_4cnt_iff hhi useOld
    rw [hfour] at hcmpIff
    dsimp only [allocSlotOff_cnt1, allocSlotOff_cnt2] at hpc ⊢
    wp_sym_steps
    wp_if hodd
    · have hfix : ∀ f, cnt < 2 ^ f → cnt = Cost.halveUsage f useOld.toNat cnt := by
        have hodd' : cnt % 2 = 1 := ofNat64_lsb_iff.mp hodd
        intro f _; cases f with
        | zero => rfl
        | succ f => simp only [Cost.halveUsage]; split <;> first | omega | rfl
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun]) ⟨cnt, hlo, Nat.le_refl _, hfix, by simp [hrun],
        by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, by simpa using hx20, ?_, rfl⟩
      intro r _ h1 _
      simp only [State.readReg64_setPC, State.readReg64_writeReg64_ne _ _ _ _ h1]
    · have hge2 : 2 ≤ cnt := by
        apply Classical.byContradiction; intro hlt
        have hc1 : cnt = 1 := by omega
        subst hc1; exact hodd rfl
      wp_sym_steps
      wp_if hcmp
      · have hcmpN : useOld.toNat < 4 * cnt := hcmp
        have hev : cnt % 2 = 0 := by have := mt ofNat64_lsb_iff.mpr hodd; omega
        refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_cnt1)
          (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
            sj.readReg64 .x20 = BitVec.ofNat 64 (cnt / 2) ∧ sj.readReg64 .x2 = useOld ∧
            ∀ r, r ≠ .x0 → r ≠ .x20 → sj.readReg64 r = s.readReg64 r) ?_ ?_
        · dsimp only [allocSlotOff_cnt1]
          wp_sym_steps
          refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
            by simpa using asr32_cnt_half hhi, by simpa using hx2, ?_⟩, by sep_entail⟩
          intro r hr0 hr20
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr20,
            State.readReg64_writeReg64_ne _ _ _ _ hr0]
        · intro sj hjpc hjrun ⟨hjsp, hjal, hjpsp, hj20, hj2, hjr⟩
          have hstep := ih (cnt / 2) (by omega) sj useOld Frame (by omega) (by omega)
            hjpc hjrun hj20 hj2
          dsimp only [allocSlotOff_cnt2] at hstep
          refine SepWP.mono hstep ?_
          intro sf P_f _ _ ⟨cnt1, hc1lo, hc1hi, hhalf, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
          refine ⟨cnt1, hc1lo, by omega, ?_, h1, h2.trans hjsp, h3.trans hjal,
            hjpsp.trans hpsp2, h6, h7, ?_, hPf⟩
          · intro f hf
            cases f with
            | zero => rw [Nat.pow_zero] at hf; omega
            | succ f =>
              simp only [Cost.halveUsage]; split
              · exact hhalf f (by rw [Nat.pow_succ] at hf; omega)
              · omega
          · intro r hr0 hr1 hr20; exact (hregs r hr0 hr1 hr20).trans (hjr r hr0 hr20)
      · have hcmpN : 4 * cnt ≤ useOld.toNat := by
          omega
        wp_sym_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨cnt, hlo, Nat.le_refl _,
          fun f _ => (Cost.halveUsage_of_le f _ _ hcmpN).symm, by simp [hrun],
          by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, by simpa using hx20, ?_, rfl⟩
        intro r hr0 hr1 _
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr1,
          State.readReg64_writeReg64_ne _ _ _ _ hr0]

theorem raw_slot_count_loop2 [RlpRawPlaced] :
    ∀ (cnt : Nat) (s : State) (stride : Nat) (Frame : SepProp),
      1 ≤ cnt → cnt ≤ 32 → 16 ≤ stride → stride ≤ 131056 →
      s.pc = rawPl26.base + allocSlotOff_cnt2 → s.status = .Running →
      s.readReg64 .x20 = BitVec.ofNat 64 cnt →
      s.readReg64 .x27 = BitVec.ofNat 64 stride →
      s.readReg64 .x1 = 1048575#64 →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_cnt_join) s Frame
        (fun sf P_f => ∃ cnt2, 1 ≤ cnt2 ∧ cnt2 ≤ cnt ∧ cnt2 * stride ≤ 1048575 ∧
          (∀ f, cnt < 2 ^ f → cnt2 = Cost.halveSize f stride cnt) ∧
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 cnt2 ∧
          (∀ r, r ≠ .x0 → r ≠ .x20 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = Frame)
        (fun _ => ⌜False⌝) := by
  intro cnt
  induction cnt using Nat.strongRecOn with
  | ind cnt ih =>
    intro s stride Frame hlo hhi hslo hshi hpc hrun hx20 hx27 hx1
    have hprod_bd : cnt * stride ≤ 32 * 131056 := Nat.mul_le_mul hhi hshi
    dsimp only [allocSlotOff_cnt2, allocSlotOff_cnt_join] at hpc ⊢
    wp_sym_steps
    wp_if hgt
    · rw [smull_stride_cnt hhi hshi, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hgt
      change 1048575 < (cnt * stride) % (2 ^ 64) at hgt
      rw [Nat.mod_eq_of_lt (by omega)] at hgt
      have hge2 : 2 ≤ cnt := by
        apply Classical.byContradiction; intro hlt
        have hc1 : cnt = 1 := by omega
        subst hc1; omega
      refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_cnt2)
        (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
          sj.readReg64 .x20 = BitVec.ofNat 64 (cnt / 2) ∧
          sj.readReg64 .x27 = BitVec.ofNat 64 stride ∧ sj.readReg64 .x1 = 1048575#64 ∧
          ∀ r, r ≠ .x0 → r ≠ .x20 → sj.readReg64 r = s.readReg64 r) ?_ ?_
      · dsimp only [allocSlotOff_cnt2]
        wp_sym_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simpa using asr32_cnt_half hhi, by simpa using hx27, by simpa using hx1, ?_⟩,
          by sep_entail⟩
        intro r hr0 hr20
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr20,
          State.readReg64_writeReg64_ne _ _ _ _ hr0]
      · intro sj hjpc hjrun ⟨hjsp, hjal, hjpsp, hj20, hj27, hj1, hjr⟩
        have hstep := ih (cnt / 2) (by omega) sj stride Frame (by omega) (by omega) hslo hshi
          hjpc hjrun hj20 hj27 hj1
        dsimp only [allocSlotOff_cnt_join] at hstep
        refine SepWP.mono hstep ?_
        intro sf P_f _ _ ⟨cnt2, hc2lo, hc2hi, hprod, hhalf, h1, h2, h3, hpsp2, h6, hregs, hPf⟩
        refine ⟨cnt2, hc2lo, by omega, hprod, ?_, h1, h2.trans hjsp, h3.trans hjal,
          hjpsp.trans hpsp2, h6, ?_, hPf⟩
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
        by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simpa using hx20, ?_, rfl⟩
      intro r hr0 _
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr0]


end CaseStudies.AlloyRlp.Proofs.Raw
