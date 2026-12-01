module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootContext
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

theorem raw_slot_root_req_round [RlpRawPlaced]
    (s : State) (sc req cnt_cur len_cur : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (h25_stride : sc ≤ 25 → slotStride sc + 16 ≤ 65536)
    (hCur : RootMmapParamsOk sc cnt_cur len_cur)
    (hCurLen : len_cur = pageAlignUp (cnt_cur * slotStride sc + 16))
    (hpc : s.pc = rawPl26.base + allocSlotOff_req_round) (hrun : s.status = .Running)
    (hx3 : s.readReg64 .x3 = 4095#64) (hx4 : s.readReg64 .x4 = 4096#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt_cur)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 len_cur) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∀ x5, Cost.RootLenOk sc cnt_cur len (s.readReg64 .x2) x5) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  dsimp only [allocSlotOff_req_round, allocSlotOff_mmap_go] at hpc ⊢
  have ⟨hslo, hshi⟩ := slotStride_bounds_48 hsc
  have hreq_hi : req + 20 ≤ slotStride sc + 16 := by
    unfold nominalSlotCap slotStride at *; omega
  obtain ⟨hbv_req, h4096_req, hdvd_req, hle1M_req, hle64_req⟩ :=
    align4096_bv_eq (m := req + 20) (by omega) (by omega)
  have hge_req := pageAlignUp_le (req + 20)
  have hlt_req := pageAlignUp_lt (req + 20)
  have h4_req : 0 < pageAlignUp (req + 20) / 4096 := Nat.div_pos h4096_req (by omega)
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
  have hCurFit : req + 20 ≤ len_cur := by
    have hm := Nat.mul_le_mul_right (slotStride sc) hCur.1
    have hp := pageAlignUp_le (cnt_cur * slotStride sc + 16)
    rw [hCurLen]; omega
  wp_sym_steps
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
    wp_sym_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨1, pageAlignUp (req + 20), hOk1, (fun _ => hge_req), hLen1,
      by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, ?_, ?_, rfl⟩
    · simp; rw [neg_k_sub 20#64 _ _ (by decide), hr20, hbv_req]
    · intro r h0 h20 h25 h26
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h26,
        State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]
  · have hge_str : slotStride sc + 16 ≤ pageAlignUp (req + 20) := by
      rw [hx25_eq _ (by decide), BitVec.ult, decide_eq_true_eq, hx0_nat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pageAlignUp (req + 20) < 2 ^ 64)] at hlo1
      omega
    wp_sym_steps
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
      refine SepWP.done rfl (by simp [hrun]) ⟨cnt_cur, len_cur, hCur, (fun _ => hCurFit), hLenCur,
        by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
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
      wp_sym_steps
      have hhi_cur : cnt_cur ≤ 32 := hCur.2.1
      have hw20 : BitVec.setWidth 64 (BitVec.ofNat 32 cnt_cur) = BitVec.ofNat 64 cnt_cur := by bv_omega
      have hc31 : (BitVec.ofNat 32 (2 * cnt_cur))[31] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * cnt_cur < 2^32)]
        exact Nat.testBit_lt_two_pow (by omega)
      have hmask : BitVec.setWidth 64 (BitVec.ofNat 32 (2 * cnt_cur)) &&& 4294967295#64 =
          BitVec.ofNat 64 (2 * cnt_cur) := by
        have hm (v : BitVec 32) : v.setWidth 64 &&& 4294967295#64 = v.setWidth 64 := by bv_robdd
        rw [hm]; bv_omega
      have hc30 := cnt32_bit30_false hhi_cur
      have hlsl1 := lsl1_and_m32_eq hhi_cur
      by_cases hcond : (BitVec.ofNat 64 (2 * cnt_cur)).ule (s.readReg64 (Reg.gpr 2#5)) = true
      · have hLenCur : ∀ x5, Cost.RootLenOk sc cnt_cur len_cur (s.readReg64 .x2) x5 :=
          fun _ => Or.inr ⟨hCurLen, fun _ _ _ => hcond⟩
        refine SepWP.done rfl (by simp [hrun]) ⟨cnt_cur, len_cur, hCur, (fun _ => hCurFit), hLenCur,
          by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), ?_, ?_, ?_, rfl⟩
        · simp [hmask, hc31, hc30, hlsl1, hcond, hw20]
        · simp [hmask, hc31, hc30, hlsl1, hcond, hCurLen]
        · intro r h0 h20 h25 h26
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h26,
            State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]
      · have hLen2 : ∀ x5, Cost.RootLenOk sc cnt_cur (pageAlignUp (req + 20)) (s.readReg64 .x2) x5 :=
          fun _ => Or.inl (Nat.le_of_eq hAlignEq)
        refine SepWP.done rfl (by simp [hrun]) ⟨1, pageAlignUp (req + 20), hOk2, (fun _ => hge_req), hLen2,
          by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), ?_, ?_, ?_, rfl⟩
        · simp [hmask, hc31, hc30, hlsl1, hcond]
        · simp [hmask, hc31, hc30, hlsl1, hcond]; rw [neg_k_sub 20#64 _ _ (by decide), hr20, hbv_req]
        · intro r h0 h20 h25 h26
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h26,
            State.readReg64_writeReg64_ne _ _ _ _ h0, State.readReg64_writeReg64_ne _ _ _ _ h25]


end CaseStudies.AlloyRlp.Proofs.Raw
