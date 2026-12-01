/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedHeader
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupZeroMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupZero 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [2208 → 2236]

private theorem split_slot_byte (base : BitVec 64) (bs : List (BitVec 8)) {idx : Nat}
    (hidx : idx < bs.length) :
    (base ↦ₛ bs) =
      (((base + BitVec.ofNat 64 idx) ↦₈ (bs[idx]'hidx)) ∗
       (base ↦ₛ bs.take idx) ∗
       ((base + BitVec.ofNat 64 (idx + 1)) ↦ₛ bs.drop (idx + 1))) := by
  have heq : bs = bs.take idx ++ [bs[idx]'hidx] ++ bs.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx,
      List.take_append_drop]
  have htl : (bs.take idx).length = idx := List.length_take_of_le (by omega)
  conv => lhs; rw [heq]
  rw [List.append_assoc, pointsToBytes_append, htl, List.singleton_append, pointsToBytes_cons,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  ac_rfl

private theorem fold_slot_byte_set (base : BitVec 64) (bs : List (BitVec 8)) {idx : Nat}
    (hidx : idx < bs.length) (v : BitVec 8) :
    (((base + BitVec.ofNat 64 idx) ↦₈ v) ∗
     (base ↦ₛ bs.take idx) ∗
     ((base + BitVec.ofNat 64 (idx + 1)) ↦ₛ bs.drop (idx + 1))) =
      (base ↦ₛ bs.set idx v) := by
  have hlen : idx < (bs.set idx v).length := by simp [hidx]
  rw [split_slot_byte base (bs.set idx v) hlen]
  simp [List.getElem_set_self, List.take_set_of_le (Nat.le_refl idx),
    List.drop_set_of_lt (Nat.lt_succ_self idx)]


/-- The actual marker-zeroing loop terminates for every remaining iteration.
Only the marker bytes change; permissions and physical capacity are exact. -/

theorem tierCAllocatorVm_group_nested_zero [RlpTierCHeapPlaced]
    (rem k cnt' stride baseOff : Nat) (s : State) (slotBase mb : BitVec 64)
    (bs : List (BitVec 8)) (Frame : SepProp)
    (hrem_pos0 : 1 ≤ rem) (hrem : k + rem = cnt' + 1)
    (hcnt_lo : 2 ≤ cnt') (hcnt_hi : cnt' ≤ 32)
    (hstride_pos : 16 ≤ stride) (hstride_hi : stride ≤ 2032)
    (hbase_eq : slotBase + BitVec.ofNat 64 baseOff = mb + 12#64)
    (hfit : baseOff + cnt' * stride < bs.length)
    (hbs_hi : bs.length ≤ 131072)
    (hpc : s.pc = tierCGroupZeroPl26.base + 2208#64) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = mb + BitVec.ofNat 64 (12 + k * stride))
    (hw2 : s.readReg32 .x2 = BitVec.ofNat 32 k)
    (hw3 : s.readReg32 .x3 = BitVec.ofNat 32 (cnt' + 1))
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 stride) :
    SepWP (tierCGroupZeroPC26.rebase tierCGroupZeroPl26.base (fun _ => none)) (tierCGroupZeroPl26.base + 1188#64) s
      ((slotBase ↦ₛ bs) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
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
      wp_str8_perm m1 hm1
      wp_steps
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
        ⟨by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, hm1, rfl, ?_, ?_, ?_,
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
      refine SepWP.seq (mid := tierCGroupZeroPl26.base + 2208#64)
        (Mid := fun s1 P1 =>
          (s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ PureStatePres s s1 ∧ s1.mem.perm = s.mem.perm ∧ s1.physMemAvail = s.physMemAvail ∧
            s1.readReg64 .x1 = mb + BitVec.ofNat 64 (12 + (k + 1) * stride) ∧
            s1.readReg32 .x2 = BitVec.ofNat 32 (k + 1) ∧
            s1.readReg32 .x3 = BitVec.ofNat 32 (cnt' + 1) ∧
            s1.readReg64 .x20 = BitVec.ofNat 64 cnt' ∧
            s1.readReg64 .x24 = BitVec.ofNat 64 stride ∧
            (∀ r, r ≠ .x1 → r ≠ .x2 → s1.readReg64 r = s.readReg64 r)) ∧
          P1 = ((slotBase ↦ₛ bs.set (baseOff + k * stride) 0#8) ∗ Frame)) ?_ ?_
      ·
        wp_str8_perm m1 hm1
        wp_steps
        conv => arg 4; rw [← hSlotAddr]
        have hfoldF : (((slotBase + BitVec.ofNat 64 (baseOff + k * stride)) ↦₈ 0#8) ∗
            (slotBase ↦ₛ bs.take (baseOff + k * stride)) ∗
            ((slotBase + BitVec.ofNat 64 (baseOff + k * stride + 1)) ↦ₛ
              bs.drop (baseOff + k * stride + 1)) ∗ Frame) =
            ((slotBase ↦ₛ bs.set (baseOff + k * stride) 0#8) ∗ Frame) := by
          simpa only [sepConj_assoc] using congrArg (· ∗ Frame) (fold_slot_byte_set slotBase bs hoff_lt 0#8)
        refine SepWP.done rfl (by simp [hrun])
          ⟨⟨by simp, by simp [State.spAligned], psp_rfl, hm1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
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
      · intro s1 P1 hpc1 hrun1 ⟨⟨hsp1, hal1, hpsp1, hperm1, hphys1, hx1_1, hw2_1, hw3_1, hx20_1, hx24_1, hregs1⟩, hP1⟩
        subst hP1
        have hstep := ih (k + 1) s1 (bs.set (baseOff + k * stride) 0#8)
          (by omega) (by omega) (by rw [List.length_set]; exact hfit)
          (by rw [List.length_set]; exact hbs_hi)
          hpc1 hrun1 hx1_1 hw2_1 hw3_1 hx20_1 hx24_1
        refine SepWP.mono hstep ?_
        rintro sf P_f _ _ ⟨hsf_run, hsf_sp, hsf_al, hpsp2, hperm2, hphys2, hsf1, hsf2, hsf_regs,
          bs', hbs'_len, hbs'_zero, hbs'_other, hPf⟩
        refine ⟨hsf_run, hsf_sp.trans hsp1, hsf_al.trans hal1, hpsp1.trans hpsp2, hperm2.trans hperm1, hphys2.trans hphys1,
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


end CaseStudies.AlloyRlp.Proofs
