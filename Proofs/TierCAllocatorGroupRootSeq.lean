/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootBounces

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupSeqMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupSeq 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [988 → 1020, 1332 → 1388]

@[simp, arm64_norm, wp_norm] theorem tierCGroupSeq_context [RlpTierCHeapPlaced] :
    tierCGroupSeqPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupSeqPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupSeqPC26_rebase_fetch_0x3dc [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupSeqPC26.rebase b X).fetch (b + 988#64) =
      some (.addSubImm .W64 .ADD .x3 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c3#32) (r :=
    { off := 988, kind := .addLo12, sym := "__malloc_context" }) tierCGroupSeqPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupSeq26_code_eq tierCGroupSeq26_tree_size tierCGroupSeqPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupSeq_context] using
      (blk_target_ext_zero (lib := tierCGroupSeqLib26) (pl := tierCGroupSeqPl26)
        (r := { off := 988, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCGroupSeqPC26_rebase_fetch_0x548 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupSeqPC26.rebase b X).fetch (b + 1352#64) =
      some (.addSubImm .W64 .ADD .x1 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c1#32) (r :=
    { off := 1352, kind := .addLo12, sym := "__malloc_context" }) tierCGroupSeqPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupSeq26_code_eq tierCGroupSeq26_tree_size tierCGroupSeqPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupSeq_context] using
      (blk_target_ext_zero (lib := tierCGroupSeqLib26) (pl := tierCGroupSeqPl26)
        (r := { off := 1352, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCGroupSeqPC26_rebase_fetch_0x55c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupSeqPC26.rebase b X).fetch (b + 1372#64) =
      some (.addSubImm .W64 .ADD .x3 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c3#32) (r :=
    { off := 1372, kind := .addLo12, sym := "__malloc_context" }) tierCGroupSeqPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupSeq26_code_eq tierCGroupSeq26_tree_size tierCGroupSeqPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupSeq_context] using
      (blk_target_ext_zero (lib := tierCGroupSeqLib26) (pl := tierCGroupSeqPl26)
        (r := { off := 1372, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem split_words64 (base : BitVec 64) (ws : List (BitVec 64)) {idx : Nat}
    (hidx : idx < ws.length) :
    (base ↦₆₄* ws) =
      (((base + BitVec.ofNat 64 (8 * idx)) ↦₆₄ (ws[idx]'hidx)) ∗
       (base ↦₆₄* ws.take idx) ∗
       ((base + BitVec.ofNat 64 (8 * (idx + 1))) ↦₆₄* ws.drop (idx + 1))) := by
  have heq : ws = ws.take idx ++ [ws[idx]'hidx] ++ ws.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hidx,
      List.take_append_drop]
  have htl : (ws.take idx).length = idx := List.length_take_of_le (by omega)
  conv => lhs; rw [heq]
  rw [List.append_assoc, pointsToWords64_append, htl, List.singleton_append, pointsToWords64_cons,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  have h8 : 8 * idx + 8 = 8 * (idx + 1) := by omega
  rw [h8]; ac_rfl

private theorem sc_next_off_check :
    ((List.range 32).all fun sc =>
      let w1 := BitVec.setWidth 32 (BitVec.ofNat 64 sc) + 1#32
      (BitVec.signExtend 64 w1 <<< 3) + 0x1d0#64 ==
        464#64 + BitVec.ofNat 64 (8 * (sc + 1))) = true := by decide +kernel

private theorem sc_next_off_eq (ctxAddr : BitVec 64) {sc : Nat} (hsc31 : sc ≤ 31) :
    ctxAddr + (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) + 1#32) <<< 3) +
      0x1d0#64 = ctxAddr + 464#64 + BitVec.ofNat 64 (8 * (sc + 1)) := by
  have ha := List.all_eq_true.mp sc_next_off_check sc (List.mem_range.mpr (by omega))
  rw [beq_iff_eq] at ha
  rw [BitVec.add_assoc ctxAddr _ 0x1d0#64, ha, ← BitVec.add_assoc]

theorem tierCAllocatorVm_group_unmap_zero_loop [RlpTierCHeapPlaced]
    :
    ∀ (rem : Nat) (s : State) (bs : List (BitVec 8)) (seqOld : BitVec 8) (Frame : SepProp),
      1 ≤ rem → rem ≤ 32 → bs.length = rem →
      s.pc = tierCGroupSeqPl26.base + 1340#64 → s.status = .Running →
      s.readReg64 .x1 = tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (848 + (32 - rem)) →
      s.readReg64 .x3 = tierCEnframeStoreAddrs.ctx + 880#64 →
      s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx →
      SepWP (tierCGroupSeqPC26.rebase tierCGroupSeqPl26.base (fun _ => none)) (tierCGroupSeqPl26.base + 1008#64) s
        (((tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (848 + (32 - rem))) ↦ₛ bs) ∗
         ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seqOld) ∗ Frame)
        (fun sf P_f => sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧ PureStatePres s sf ∧
          (∀ r, r ≠ .x1 → r ≠ .x3 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = (((tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (848 + (32 - rem))) ↦ₛ List.replicate rem 0#8) ∗
                 ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ 1#8) ∗ Frame))
        (fun _ => ⌜False⌝) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro s bs seqOld Frame _ hk32 hlen hpc hrun hx1 hx3 hx22
    cases bs with
    | nil => simp at hlen
    | cons b0 rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          have h1eq : tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (848 + (32 - 1)) = tierCEnframeStoreAddrs.ctx + 879#64 := rfl
          have h1next : tierCEnframeStoreAddrs.ctx + 879#64 + 1#64 = tierCEnframeStoreAddrs.ctx + 880#64 := by bv_robdd
          rw [h1eq] at hx1 ⊢
          conv => arg 4; simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc]
          wp_str8_perm m1 hm1
          wp_steps 4
          wp_str8_perm m2 hm2
          wp_steps
          refine SepWP.done rfl (by simp [hrun]) ⟨by simp [hrun], by simp, by simp [State.spAligned],
            hm2.trans hm1, rfl, psp_rfl, ?_, ?_⟩
          · intro r hr1 hr3
            simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
              State.readReg64_writeReg64_ne _ _ _ _ hr3, State.readReg64_writeReg64_ne _ _ _ _ hr1]
          · simp [List.replicate, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      | succ m =>
        have hoff0 : 848 + (32 - (m + 1 + 1)) = 878 - m := by omega
        have hoff1 : 848 + (32 - (m + 1)) = 879 - m := by omega
        have hstep_addr : tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (878 - m) + 1#64 =
            tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (879 - m) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [hoff0] at hx1 ⊢
        conv => arg 4; simp only [pointsToBytes_cons, hstep_addr, sepConj_assoc]
        wp_str8_perm m1 hm1
        wp_steps 2
        wp_if hbr
        · refine SepWP.seq (mid := tierCGroupSeqPl26.base + 1340#64)
            (Mid := fun sj Pj =>
              (sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ sj.mem.perm = s.mem.perm ∧ sj.physMemAvail = s.physMemAvail ∧ PureStatePres s sj ∧
                sj.readReg64 .x1 = tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (879 - m) ∧
                sj.readReg64 .x3 = tierCEnframeStoreAddrs.ctx + 880#64 ∧ sj.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
                ∀ r, r ≠ .x1 → sj.readReg64 r = s.readReg64 r) ∧
              Pj = (((tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (879 - m)) ↦ₛ rest) ∗
                ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seqOld) ∗
                ((tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (878 - m)) ↦₈ 0#8) ∗ Frame)) ?_ ?_
          · refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], hm1, rfl, psp_rfl,
              by simp, by simpa using hx3, by simpa using hx22, ?_⟩,
              by ac_rfl⟩
            intro r hr1
            simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
              State.readReg64_writeReg64_ne _ _ _ _ hr1]
          · intro sj Pj hjpc hjrun ⟨⟨hsp, hal, hperm, hphys, hpsp, hj1, hj3, hj22, hjr⟩, hPj⟩
            subst hPj
            rw [← hoff1] at hj1
            conv => arg 4; rw [← hoff1]
            have hrec := ih sj rest seqOld
              (((tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (878 - m)) ↦₈ 0#8) ∗ Frame)
              (by omega) (by omega) hlen hjpc hjrun hj1 hj3 hj22
            refine SepWP.mono hrec ?_
            intro sf P_f _ _ ⟨hsfrun, hsp2, hal2, hperm2, hphys2, hpsp2, hregs2, hPf⟩
            refine ⟨hsfrun, hsp2.trans hsp, hal2.trans hal, hperm2.trans hperm, hphys2.trans hphys, hpsp.trans hpsp2,
              fun r hr1 hr3 => (hregs2 r hr1 hr3).trans (hjr r hr1), ?_⟩
            rw [hPf, hoff1]
            simp only [List.replicate_succ, pointsToBytes_cons, hstep_addr]
            ac_rfl
        · have ht := congrArg BitVec.toNat hbr
          rw [BitVec.toNat_ofNat] at ht
          change 880 = (879 - m) % (2 ^ 64) at ht
          rw [Nat.mod_eq_of_lt (by omega)] at ht; omega

private theorem cmp_sc31_slt {sc : Nat} (h32 : 32 ≤ sc) (hsc : sc < 48) :
    (31#32).slt (BitVec.setWidth 32 (BitVec.ofNat 64 sc)) = true := by
  have hw : BitVec.setWidth 32 (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := by bv_omega
  rw [hw, BitVec.slt, decide_eq_true_eq]
  have hs1 : (31#32).toInt = 31 := rfl
  have hs2 : (BitVec.ofNat 32 sc).toInt = (sc : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
    simp [show ¬ (2 * sc ≥ 2 ^ 32) by omega]
  rw [hs1, hs2]; omega

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_root_seq_usage [RlpTierCHeapPlaced]
    (s : State) (sc : Nat)
    (usageByClass : List (BitVec 64)) (unmapSeq : List (BitVec 8)) (seq : BitVec 8)
    (Frame : SepProp)
    (hsc : sc < 48) (hUseL : usageByClass.length = 48) (hUnmL : unmapSeq.length = 32)
    (hpc : s.pc = tierCGroupSeqPl26.base + 988#64) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = BitVec.zeroExtend 64 seq)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc) :
    SepWP (tierCGroupSeqPC26.rebase tierCGroupSeqPl26.base (fun _ => none)) (tierCGroupSeqPl26.base + 1024#64) s
      (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗ ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq) ∗
       ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq) ∗ Frame)
      (fun sf P_f => ∃ unmapSeq' seq', unmapSeq'.length = 32 ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧ PureStatePres s sf ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → sf.readReg64 r = s.readReg64 r) ∧
        (31 < sc → sf.readReg64 .x2 = s.readReg64 .x2) ∧
        P_f = (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗ ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq') ∗
               ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq') ∗ Frame))
      (fun _ => ⌜False⌝) := by
  refine SepWP.seq (mid := tierCGroupSeqPl26.base + 1008#64)
    (Mid := fun sj Pj => ∃ unmapSeq' seq', unmapSeq'.length = 32 ∧
      sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ sj.mem.perm = s.mem.perm ∧ sj.physMemAvail = s.physMemAvail ∧ PureStatePres s sj ∧
      (∀ r, r ≠ .x1 → r ≠ .x3 → sj.readReg64 r = s.readReg64 r) ∧
      Pj = (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗ ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq') ∗
            ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq') ∗ Frame)) ?_ ?_
  ·
    wp_steps
    wp_if heq255
    · refine SepWP.seq (mid := tierCGroupSeqPl26.base + 1340#64)
        (Mid := fun sl Pl =>
          (sl.sp = s.sp ∧ sl.spAligned = s.spAligned ∧ sl.mem.perm = s.mem.perm ∧ sl.physMemAvail = s.physMemAvail ∧ PureStatePres s sl ∧
           sl.readReg64 .x1 = tierCEnframeStoreAddrs.ctx + 848#64 ∧ sl.readReg64 .x3 = tierCEnframeStoreAddrs.ctx + 880#64 ∧
           sl.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
           ∀ r, r ≠ .x1 → r ≠ .x3 → sl.readReg64 r = s.readReg64 r) ∧
          Pl = (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗ ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq) ∗
                ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq) ∗ Frame)) ?_ ?_
      ·
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], rfl, rfl, psp_rfl,
          by simp, by simp, by simpa using hx22, fun r h1 h3 => ?_⟩, rfl⟩
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
      · intro sl Pl hlpc hlrun ⟨⟨hsp, hal, hperm, hphys, hpsp, hl1, hl3, hl22, hlr⟩, hPl⟩
        subst hPl
        have h848 : tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (848 + (32 - 32)) = tierCEnframeStoreAddrs.ctx + 848#64 := rfl
        conv => arg 4; rw [show (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗
            ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq) ∗ ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq) ∗ Frame) =
          (((tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (848 + (32 - 32))) ↦ₛ unmapSeq) ∗
            ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq) ∗ (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗ Frame)) by
          rw [h848]; ac_rfl]
        have hz := tierCAllocatorVm_group_unmap_zero_loop
          32 sl unmapSeq seq (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* usageByClass) ∗ Frame)
          (by omega) (by omega) hUnmL hlpc hlrun hl1 hl3 hl22
        refine SepWP.mono hz ?_
        intro sj Pj _ _ ⟨_, hsp2, hal2, hperm2, hphys2, hpsp2, hregs2, hPj⟩
        refine ⟨List.replicate 32 0#8, 1#8, by simp, hsp2.trans hsp, hal2.trans hal,
          hperm2.trans hperm, hphys2.trans hphys, hpsp.trans hpsp2, fun r h1 h3 => (hregs2 r h1 h3).trans (hlr r h1 h3), ?_⟩
        rw [hPj, h848]; ac_rfl
    ·
      wp_step
      wp_str8_perm m1 hm1
      refine SepWP.done rfl (by simp [hrun]) ⟨unmapSeq, _, hUnmL, by simp,
        by simp [State.spAligned], hm1, rfl, psp_rfl, fun r h1 h3 => ?_, rfl⟩
      simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h1, State.readReg64_writeReg64_ne _ _ _ _ h3]
  · intro sj Pj hjpc hjrun ⟨unmapSeq', seq', hUnmL', hsp1, hal1, hperm1, hphys1, hpsp1, hjr, hPj⟩
    subst hPj
    have hj21 : sj.readReg64 .x21 = BitVec.ofNat 64 sc := by
      rw [hjr .x21 (by decide) (by decide), hx21]
    have hj22 : sj.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx := by
      rw [hjr .x22 (by decide) (by decide), hx22]
    by_cases hsc31 : sc ≤ 31
    · wp_steps
      wp_if hne
      · have hidx : sc + 1 < usageByClass.length := by omega
        have hoff := sc_next_off_eq tierCEnframeStoreAddrs.ctx hsc31
        conv => arg 4; rw [split_words64 (tierCEnframeStoreAddrs.ctx + 464#64) usageByClass hidx]; simp only [sepConj_assoc]
        wp_steps
        refine SepWP.done rfl (by simp [hjrun]) ⟨unmapSeq', seq', hUnmL', by simp [hjrun],
          (by simp : _ = sj.sp).trans hsp1, (by simpa [State.spAligned] using hal1),
          hperm1, hphys1, hpsp1.trans psp_rfl, fun r h1 h2 h3 => ?_, fun h => absurd h (by omega), ?_⟩
        · rw [← hjr r h1 h3]
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
            State.readReg64_writeReg64_ne _ _ _ _ h3]
        · conv => rhs; rw [split_words64 (tierCEnframeStoreAddrs.ctx + 464#64) usageByClass hidx]
          simp only [sepConj_assoc]
      · refine SepWP.done rfl (by simp [hjrun]) ⟨unmapSeq', seq', hUnmL', by simp [hjrun],
          (by simp : _ = sj.sp).trans hsp1, (by simpa [State.spAligned] using hal1),
          hperm1, hphys1, hpsp1.trans psp_rfl, fun r h1 _ h3 => ?_, fun h => absurd h (by omega), rfl⟩
        rw [← hjr r h1 h3]
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h1]
    · have hslt := cmp_sc31_slt (by omega) hsc
      wp_steps
      wp_if hne
      · simp at hne
      · refine SepWP.done rfl (by simp [hjrun]) ⟨unmapSeq', seq', hUnmL', by simp [hjrun],
          (by simp : _ = sj.sp).trans hsp1, (by simpa [State.spAligned] using hal1),
          hperm1, hphys1, hpsp1.trans psp_rfl, fun r h1 _ h3 => ?_, fun _ => ?_, rfl⟩
        · rw [← hjr r h1 h3]
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h1]
        · rw [← hjr .x2 (by decide) (by decide)]
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ (show Reg.x2 ≠ Reg.x1 by decide)]


end CaseStudies.AlloyRlp.Proofs
