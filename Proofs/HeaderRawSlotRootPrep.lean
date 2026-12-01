module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootRound
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage4
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Real block26 root-group size selection, retaining exact permissions and
physical budget. Arithmetic facts reuse the verified allocator model; all
instruction steps run on the linked Tier C program with standard SVC. -/

theorem raw_slot_root_cnt_mul [RlpRawPlaced]
    (s : State) (sc req c : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hclo : 2 ≤ c) (hchi : c ≤ 5)
    (hpc : s.pc = rawPl26.base + allocSlotOff_cnt_mul) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 c) (hx4 : s.readReg64 .x4 = 4096#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 c)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∀ x5, Cost.RootLenOk sc c len (s.readReg64 .x2) x5) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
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
  refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_req_round)
    (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
      sj.readReg64 .x3 = 4095#64 ∧ sj.readReg64 .x4 = 4096#64 ∧
      sj.readReg64 .x20 = BitVec.ofNat 64 c ∧
      sj.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
      sj.readReg64 .x25 = BitVec.ofNat 64 req ∧
      sj.readReg64 .x26 = BitVec.ofNat 64 (pageAlignUp (c * slotStride sc + 16)) ∧
      ∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x26 → sj.readReg64 r = s.readReg64 r) ?_ ?_
  · dsimp only [allocSlotOff_cnt_mul, allocSlotOff_req_round] at hpc ⊢
    wp_sym_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
      by simp, by simpa using hx4, by simpa using hx20, by simpa using hx24,
      by simpa using hx25, ?_, ?_⟩, by sep_entail⟩
    · rw [mul_stride_cnt_eq']; simp; rw [neg_k_sub 16#64 _ _ (by decide), hadd16, hbv_c]
    · intro r h0 h3 h26
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ h26, State.readReg64_writeReg64_ne _ _ _ _ h0,
        State.readReg64_writeReg64_ne _ _ _ _ h3]
  · intro sj hjpc hjrun ⟨hsp, hal, hpsp, hj3, hj4, hj20, hj24, hj25, hj26, hjr⟩
    have hr := raw_slot_root_req_round sj sc req c
      (pageAlignUp (c * slotStride sc + 16)) Frame hsc hReq h1_25 hOk_c rfl
      hjpc hjrun hj3 hj4 hj20 hj24 hj25 hj26
    refine SepWP.mono hr ?_
    intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
    have hx2j : sj.readReg64 .x2 = s.readReg64 .x2 := hjr _ (by decide) (by decide) (by decide)
    exact ⟨cnt_f, len, hOk, hRq, by rw [← hx2j]; exact hLen, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
      h6, h7, fun r r0 r3 r20 r25 r26 => (hregs r r0 r20 r25 r26).trans (hjr r r0 r3 r26), hPf⟩


theorem raw_slot_root_mmap_prep [RlpRawPlaced]
    (s : State) (sc req cnt' : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hlo : 1 ≤ cnt') (hhi : cnt' ≤ 32)
    (hgt2048 : 2048 < cnt' * slotStride sc + 16)
    (hprod : cnt' * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536)
    (hpc : s.pc = rawPl26.base + allocSlotOff_mmap_prep) (hrun : s.status = .Running)
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        Cost.RootLenOk sc cnt' len (s.readReg64 .x2) (s.readReg64 .x5) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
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
  dsimp only [allocSlotOff_mmap_prep, allocSlotOff_mmap_go] at hpc ⊢
  wp_sym_steps
  wp_if hne
  · refine SepWP.join_same (pc_join := rawPl26.base + allocSlotOff_req_round)
      (fun sj => sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
        sj.readReg64 .x3 = 4095#64 ∧ sj.readReg64 .x4 = 4096#64 ∧
        sj.readReg64 .x20 = BitVec.ofNat 64 cnt' ∧
        sj.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sj.readReg64 .x25 = BitVec.ofNat 64 req ∧
        sj.readReg64 .x26 = BitVec.ofNat 64 (pageAlignUp (cnt' * slotStride sc + 16)) ∧
        ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x26 → r ≠ .x27 → sj.readReg64 r = s.readReg64 r) ?_ ?_
    · dsimp only [allocSlotOff_req_round]
      refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
        by simp, by simpa using hx4, by simpa using hx20, by simpa using hx24,
        by simpa using hx25, ?_, ?_⟩, by sep_entail⟩
      · rw [smull_stride_cnt' hhi hshi]; simp; rw [neg_k_sub 16#64 _ _ (by decide), hadd16, hbv_c]
      · intro r r0 r1 r3 r26 r27
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ r26, State.readReg64_writeReg64_ne _ _ _ _ r27,
          State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r1,
          State.readReg64_writeReg64_ne _ _ _ _ r3]
    · intro sj hjpc hjrun ⟨hsp, hal, hpsp, hj3, hj4, hj20, hj24, hj25, hj26, hjr⟩
      have hr := raw_slot_root_req_round sj sc req cnt'
        (pageAlignUp (cnt' * slotStride sc + 16)) Frame hsc hReq h1_25 hOk_c rfl
        hjpc hjrun hj3 hj4 hj20 hj24 hj25 hj26
      dsimp only [allocSlotOff_mmap_go] at hr
      refine SepWP.mono hr ?_
      intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
      have hx2j : sj.readReg64 .x2 = s.readReg64 .x2 :=
        hjr _ (by decide) (by decide) (by decide) (by decide) (by decide)
      exact ⟨cnt_f, len, hOk, hRq, by rw [← hx2j]; exact hLen _, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
        h6, h7, fun r r0 r1 r3 r20 r25 r26 r27 =>
          (hregs r r0 r20 r25 r26).trans (hjr r r0 r1 r3 r26 r27), hPf⟩
  · refine SepWP.done rfl (by simp [hrun]) ⟨cnt', pageAlignUp (cnt' * slotStride sc + 16), hOk_c, (fun _ => by
        have hReqFit : req + 20 ≤ slotStride sc + 16 := by unfold nominalSlotCap slotStride at *; omega
        have hm := Nat.mul_le_mul_right (slotStride sc) hlo
        have hp := pageAlignUp_le (cnt' * slotStride sc + 16)
        omega),
      Or.inr ⟨rfl, fun hc hx5 _ => (root_skip_x5_ne hc hx5 hne).elim⟩,
      by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simpa using hx20, ?_, ?_, rfl⟩
    · rw [smull_stride_cnt' hhi hshi]; simp; rw [neg_k_sub 16#64 _ _ (by decide), hadd16, hbv_c]
    · intro r r0 r1 r3 _ _ r26 r27
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ r26, State.readReg64_writeReg64_ne _ _ _ _ r27,
        State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r1,
        State.readReg64_writeReg64_ne _ _ _ _ r3]


end CaseStudies.AlloyRlp.Proofs.Raw
