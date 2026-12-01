module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedRequest
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage5

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Every real nested in-band marker store, including the final marker,
through the actual publication entry. The loop terminates by remaining count;
all other parent-slot bytes, code, permissions and physical budget survive. -/
theorem raw_slot_nested_zero_loop [RlpRawPlaced]
    (rem k cnt' stride baseOff : Nat) (s : State) (slotBase mb : BitVec 64)
    (bs : List (BitVec 8)) (Frame : SepProp)
    (hrem_pos0 : 1 ≤ rem) (hrem : k + rem = cnt' + 1)
    (hcnt_lo : 2 ≤ cnt') (hcnt_hi : cnt' ≤ 32)
    (hstride_pos : 16 ≤ stride) (hstride_hi : stride ≤ 2032)
    (hbase_eq : slotBase + BitVec.ofNat 64 baseOff = mb + 12#64)
    (hfit : baseOff + cnt' * stride < bs.length)
    (hbs_hi : bs.length ≤ 131072)
    (hpc : s.pc = rawPl26.base + allocSlotOff_zero_loop) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = mb + BitVec.ofNat 64 (12 + k * stride))
    (hw2 : s.readReg32 .x2 = BitVec.ofNat 32 k)
    (hw3 : s.readReg32 .x3 = BitVec.ofNat 32 (cnt' + 1))
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 stride)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_pub_add) s
      ((slotBase ↦ₛ bs) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 (cnt' - 1) ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (cnt' - 1) ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → sf.readReg64 r = s.readReg64 r) ∧
        ∃ bs' : List (BitVec 8),
          bs'.length = bs.length ∧
          (∀ j, k ≤ j → j ≤ cnt' → bs'.getD (baseOff + j * stride) 0#8 = 0#8) ∧
          (∀ idx, (∀ j, k ≤ j → j ≤ cnt' → idx ≠ baseOff + j * stride) →
            bs'.getD idx 0#8 = bs.getD idx 0#8) ∧
          (P_f ⊢ (slotBase ↦ₛ bs') ∗ Frame))
      (fun _ => ⌜False⌝) := by
  induction rem generalizing k s bs with
  | zero => omega
  | succ rem' ih =>
    have hk_le : k ≤ cnt' := by omega
    have hmul_le : k * stride ≤ cnt' * stride := Nat.mul_le_mul_right stride hk_le
    have hoff_lt : baseOff + k * stride < bs.length := by omega
    have hSlotAddr : slotBase + BitVec.ofNat 64 (baseOff + k * stride) =
        mb + BitVec.ofNat 64 (12 + k * stride) := by
      have h1 : mb + BitVec.ofNat 64 (12 + k * stride) =
          (mb + 12#64) + BitVec.ofNat 64 (k * stride) := by bv_omega
      rw [h1, ← hbase_eq]
      bv_omega
    conv => arg 4; rw [split_slot_byte slotBase bs hoff_lt, hSlotAddr]
    simp only [sepConj_assoc]
    dsimp only [allocSlotOff_zero_loop, allocSlotOff_pub_add] at hpc ⊢
    rcases Nat.eq_or_lt_of_le (by omega : 0 ≤ rem') with hrem0 | hrem_pos
    · subst hrem0
      have hk_eq : k = cnt' := by omega
      subst hk_eq
      have hcond :
          (BitVec.setWidth 32 (s.readReg64 (Reg.gpr 2#5)) + 1#32 !=
            BitVec.setWidth 32 (s.readReg64 (Reg.gpr 3#5))) = false := by
        change ((s.readReg32 .x2 + 1#32) != s.readReg32 .x3) = false
        rw [hw2, hw3]
        have : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := by bv_omega
        simp [this]
      wp_str8_cl m1 hm1 hcl hcl1
      iterate 7 wp_step
      conv => arg 4; rw [← hSlotAddr]
      have hfoldF : (((slotBase + BitVec.ofNat 64 (baseOff + k * stride)) ↦₈ 0#8) ∗
          (slotBase ↦ₛ bs.take (baseOff + k * stride)) ∗
          ((slotBase + BitVec.ofNat 64 (baseOff + k * stride + 1)) ↦ₛ
            bs.drop (baseOff + k * stride + 1)) ∗ Frame) =
          ((slotBase ↦ₛ bs.set (baseOff + k * stride) 0#8) ∗ Frame) := by
        simpa only [sepConj_assoc] using congrArg (· ∗ Frame) (fold_slot_byte_set slotBase bs hoff_lt 0#8)
      have hw20_sub :
          BitVec.setWidth 64 (BitVec.ofNat 32 k - 1#32) = BitVec.ofNat 64 (k - 1) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : (BitVec.ofNat 32 k - 1#32).toNat = k - 1 := by bv_omega
        simp [hsub, Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)]
      refine SepWP.done rfl (by simp [hrun])
        ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm1]), hcl1, ?_, ?_, ?_,
         bs.set (baseOff + k * stride) 0#8, List.length_set, ?_, ?_, ?_⟩
      · simpa using hw20_sub
      · simpa using hw20_sub
      · intro r hr1 hr2
        simp only [State.readReg64_setMem, State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr2]
      · intro j hkj hjk
        have hjeq : j = k := by omega
        subst hjeq
        simp [List.getD, List.getElem?_set_self hoff_lt]
      · intro idx hne
        have hne0 : baseOff + k * stride ≠ idx := (hne k (Nat.le_refl k) (Nat.le_refl k)).symm
        simp [List.getD, List.getElem?_set_ne hne0]
      · simp only [hfoldF]
        sep_entail
    · have hk_lt : k < cnt' := by omega
      have hcond :
          (BitVec.setWidth 32 (s.readReg64 (Reg.gpr 2#5)) + 1#32 !=
            BitVec.setWidth 32 (s.readReg64 (Reg.gpr 3#5))) = true := by
        change ((s.readReg32 .x2 + 1#32) != s.readReg32 .x3) = true
        rw [hw2, hw3, bne_iff_ne]
        intro heq
        have ht := congrArg BitVec.toNat heq
        have h1 : (BitVec.ofNat 32 k + 1#32).toNat = k + 1 := by bv_omega
        have h2 : (BitVec.ofNat 32 (cnt' + 1)).toNat = cnt' + 1 := by bv_omega
        omega
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_zero_loop)
        (Mid := fun s1 P1 =>
          (s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s1.mem ∧
            s1.readReg64 .x1 = mb + BitVec.ofNat 64 (12 + (k + 1) * stride) ∧
            s1.readReg32 .x2 = BitVec.ofNat 32 (k + 1) ∧
            s1.readReg32 .x3 = BitVec.ofNat 32 (cnt' + 1) ∧
            s1.readReg64 .x20 = BitVec.ofNat 64 cnt' ∧
            s1.readReg64 .x24 = BitVec.ofNat 64 stride ∧
            (∀ r, r ≠ .x1 → r ≠ .x2 → s1.readReg64 r = s.readReg64 r)) ∧
          P1 = ((slotBase ↦ₛ bs.set (baseOff + k * stride) 0#8) ∗ Frame)) ?_ ?_
      · dsimp only [allocSlotOff_zero_loop]
        wp_str8_cl m1 hm1 hcl hcl1
        iterate 4 wp_step
        conv => arg 4; rw [← hSlotAddr]
        have hfoldF : (((slotBase + BitVec.ofNat 64 (baseOff + k * stride)) ↦₈ 0#8) ∗
            (slotBase ↦ₛ bs.take (baseOff + k * stride)) ∗
            ((slotBase + BitVec.ofNat 64 (baseOff + k * stride + 1)) ↦ₛ
              bs.drop (baseOff + k * stride + 1)) ∗ Frame) =
            ((slotBase ↦ₛ bs.set (baseOff + k * stride) 0#8) ∗ Frame) := by
          simpa only [sepConj_assoc] using congrArg (· ∗ Frame) (fold_slot_byte_set slotBase bs hoff_lt 0#8)
        refine SepWP.done rfl (by simp [hrun])
          ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm1]), hcl1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp; have hmul1 : (k + 1) * stride = k * stride + stride := Nat.succ_mul k stride
          rw [hmul1]; bv_omega
        · simp [State.readReg32]
          change s.readReg32 .x2 + 1#32 = _
          rw [hw2]; bv_omega
        · simp [State.readReg32]; exact hw3
        · simp [hx20]
        · simp [hx24]
        · intro r hr1 hr2
          simp only [State.readReg64_setMem, State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr1, State.readReg64_writeReg64_ne _ _ _ _ hr2]
        · simp only [hfoldF]
      · intro s1 P1 hpc1 hrun1 ⟨⟨hsp1, hal1, hpsp1, hcl_1, hx1_1, hw2_1, hw3_1, hx20_1, hx24_1, hregs1⟩, hP1⟩
        subst hP1
        have hstep := ih (k + 1) s1 (bs.set (baseOff + k * stride) 0#8)
          (by omega) (by omega) (by rw [List.length_set]; exact hfit)
          (by rw [List.length_set]; exact hbs_hi)
          hpc1 hrun1 hx1_1 hw2_1 hw3_1 hx20_1 hx24_1 hcl_1
        dsimp only [allocSlotOff_pub_add] at hstep
        refine SepWP.mono hstep ?_
        rintro sf P_f _ _ ⟨hsf_run, hsf_sp, hsf_al, hpsp2, hcl_f, hsf1, hsf2, hsf_regs,
          bs', hbs'_len, hbs'_zero, hbs'_other, hPf⟩
        refine ⟨hsf_run, hsf_sp.trans hsp1, hsf_al.trans hal1, hpsp1.trans hpsp2, hcl_f,
          hsf1, hsf2, fun r hr1 hr2 => (hsf_regs r hr1 hr2).trans (hregs1 r hr1 hr2),
          bs', by rwa [List.length_set] at hbs'_len, ?_, ?_, hPf⟩
        · intro j hkj hjk
          rcases Nat.eq_or_lt_of_le hkj with hkj_eq | hgt
          · subst hkj_eq
            rw [hbs'_other (baseOff + k * stride)]
            · simp [List.getD, List.getElem?_set_self hoff_lt]
            · intro j' hj1 _ hEq
              have : k * stride < j' * stride :=
                (Nat.mul_lt_mul_right (by omega : 0 < stride)).mpr hj1
              omega
          · exact hbs'_zero j hgt hjk
        · intro idx hne
          rw [hbs'_other idx (fun j hj1 hj2 => hne j (by omega) hj2)]
          have hne0 : baseOff + k * stride ≠ idx := (hne k (Nat.le_refl k) hk_le).symm
          simp [List.getD, List.getElem?_set_ne hne0]

end CaseStudies.AlloyRlp.Proofs.Raw
