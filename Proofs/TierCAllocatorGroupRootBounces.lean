/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPrepareCount
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupBounceMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupBounce 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [860 → 940, 980 → 984]

@[simp, arm64_norm, wp_norm] theorem tierCGroupBounce_context [RlpTierCHeapPlaced] :
    tierCGroupBouncePl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupBouncePl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupBouncePC26_rebase_fetch_0x35c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupBouncePC26.rebase b X).fetch (b + 860#64) =
      some (.addSubImm .W64 .ADD .x5 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c5#32) (r :=
    { off := 860, kind := .addLo12, sym := "__malloc_context" }) tierCGroupBouncePlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupBounce26_code_eq tierCGroupBounce26_tree_size tierCGroupBouncePlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupBounce_context] using
      (blk_target_ext_zero (lib := tierCGroupBounceLib26) (pl := tierCGroupBouncePl26)
        (r := { off := 860, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem split_rw_byte (base : BitVec 64) (bs : List (BitVec 8)) {idx : Nat}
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

private theorem fold_rw_byte_set (base : BitVec 64) (bs : List (BitVec 8)) {idx : Nat}
    (hidx : idx < bs.length) (v : BitVec 8) :
    (((base + BitVec.ofNat 64 idx) ↦₈ v) ∗
     (base ↦ₛ bs.take idx) ∗
     ((base + BitVec.ofNat 64 (idx + 1)) ↦ₛ bs.drop (idx + 1))) =
      (base ↦ₛ bs.set idx v) := by
  have hlen : idx < (bs.set idx v).length := by simp [hidx]
  rw [split_rw_byte base (bs.set idx v) hlen]
  simp [List.getElem_set_self, List.take_set_of_le (Nat.le_refl idx),
    List.drop_set_of_lt (Nat.lt_succ_self idx)]

private theorem sub7_check :
    ((List.range 48).all fun sc =>
      let w3 := BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7#32
      (31#32).ult w3 ||
      (decide (7 ≤ sc ∧ sc ≤ 38) &&
       (BitVec.signExtend 64 w3 == BitVec.ofNat 64 (sc - 7)))) = true := by decide +kernel

private theorem sub7_ule_31 {sc : Nat} (hsc : sc < 48)
    (h : ¬ ((31#32).ult (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7#32) = true)) :
    7 ≤ sc ∧ sc ≤ 38 ∧
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 sc) - 7#32) =
      BitVec.ofNat 64 (sc - 7) := by
  have ha := List.all_eq_true.mp sub7_check sc (List.mem_range.mpr hsc)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
  rcases ha with hlt | ⟨⟨h1, h2⟩, h3⟩
  · exact False.elim (h hlt)
  · exact ⟨h1, h2, h3⟩

/-! Actual root-group bounce bookkeeping, preserving all permissions and physical capacity. -/

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_root_bounces [RlpTierCHeapPlaced]
    (s : State) (sc : Nat)
    (unmapSeq bounces : List (BitVec 8)) (seq : BitVec 8) (Frame : SepProp)
    (hsc : sc < 48) (hUnmL : unmapSeq.length = 32) (hBncL : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc) :
    SepWP (tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none)) (tierCGroupBouncePl26.base + 988#64) s
      (((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq) ∗ ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ bounces) ∗
       ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq) ∗ Frame)
      (fun sf P_f => ∃ bounces', bounces'.length = 32 ∧ (∀ b ∈ bounces', b.toNat ≤ 150) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        PureStatePres s sf ∧ sf.readReg64 .x1 = BitVec.zeroExtend 64 seq ∧
        (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
          sf.readReg64 r = s.readReg64 r) ∧
        (38 < sc → sf.readReg64 .x5 = 0#64 ∧ sf.readReg64 .x7 = 1#64) ∧
        P_f = (((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ unmapSeq) ∗ ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ bounces') ∗
               ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ seq) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  wp_steps
  wp_if hhi
  · wp_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨bounces, hBncL, hBnc, by simp [hrun], by simp,
      by simp [State.spAligned], rfl, rfl, psp_rfl, by simp, fun r h1 h3 h5 h7 _ _ => ?_, fun _ => ⟨by simp, by simp⟩, rfl⟩
    simp only [State.readReg64_setPC, State.readReg64_setPState,
      State.readReg64_writeReg64_ne _ _ _ _ h5, State.readReg64_writeReg64_ne _ _ _ _ h7,
      State.readReg64_writeReg64_ne _ _ _ _ h1, State.readReg64_writeReg64_ne _ _ _ _ h3]
  · obtain ⟨hsc7, hsc38, hsx⟩ := sub7_ule_31 hsc hhi
    have hidxU : sc - 7 < unmapSeq.length := by omega
    have hidxB : sc - 7 < bounces.length := by omega
    conv =>
      arg 4
      rw [split_rw_byte (tierCEnframeStoreAddrs.ctx + 848#64) unmapSeq hidxU,
          split_rw_byte (tierCEnframeStoreAddrs.ctx + 880#64) bounces hidxB]
      simp only [sepConj_assoc]
    wp_steps
    wp_if hcbz
    · refine SepWP.done rfl (by simp [hrun]) ⟨bounces, hBncL, hBnc, by simp [hrun], by simp,
        by simp [State.spAligned], rfl, rfl, psp_rfl, by simp, fun r h1 h3 h5 h7 h8 h9 => ?_,
        fun h => absurd h (by omega), ?_⟩
      · simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h7, State.readReg64_writeReg64_ne _ _ _ _ h5,
          State.readReg64_writeReg64_ne _ _ _ _ h8, State.readReg64_writeReg64_ne _ _ _ _ h9,
          State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
      · conv => rhs; rw [split_rw_byte (tierCEnframeStoreAddrs.ctx + 848#64) unmapSeq hidxU,
            split_rw_byte (tierCEnframeStoreAddrs.ctx + 880#64) bounces hidxB]
        simp only [sepConj_assoc]
    · wp_steps
      wp_if hgt9
      · refine SepWP.done rfl (by simp [hrun]) ⟨bounces, hBncL, hBnc, by simp [hrun], by simp,
          by simp [State.spAligned], rfl, rfl, psp_rfl, by simp, fun r h1 h3 h5 h7 h8 h9 => ?_,
          fun h => absurd h (by omega), ?_⟩
        · simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h9, State.readReg64_writeReg64_ne _ _ _ _ h7,
            State.readReg64_writeReg64_ne _ _ _ _ h5, State.readReg64_writeReg64_ne _ _ _ _ h8,
            State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
        · conv => rhs; rw [split_rw_byte (tierCEnframeStoreAddrs.ctx + 848#64) unmapSeq hidxU,
              split_rw_byte (tierCEnframeStoreAddrs.ctx + 880#64) bounces hidxB]
          simp only [sepConj_assoc]
      · wp_steps 4
        wp_str8_perm m1 hm1
        wp_step
        let bNew : BitVec 8 :=
          if (99#64).ule (BitVec.zeroExtend 64 (bounces[sc - 7]'hidxB)) = true
          then 150#8 else (bounces[sc - 7]'hidxB) + 1#8
        refine SepWP.done rfl (by simp [hrun]) ⟨bounces.set (sc - 7) bNew, by simp [hBncL], ?_,
          by simp [hrun], by simp, by simp [State.spAligned], hm1, rfl, psp_rfl, by simp,
          fun r h1 h3 h5 h7 h8 h9 => ?_, fun h => absurd h (by omega), ?_⟩
        · intro b hb
          rcases List.mem_or_eq_of_mem_set hb with hmem | rfl
          · exact hBnc b hmem
          · exact bounce_inc_le_150 _
        · simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h8, State.readReg64_writeReg64_ne _ _ _ _ h9,
            State.readReg64_writeReg64_ne _ _ _ _ h7, State.readReg64_writeReg64_ne _ _ _ _ h5,
            State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
        · conv => rhs; dsimp only [bNew]; rw [split_rw_byte (tierCEnframeStoreAddrs.ctx + 848#64) unmapSeq hidxU,
              ← fold_rw_byte_set (tierCEnframeStoreAddrs.ctx + 880#64) bounces hidxB]
          simp only [sepConj_assoc]
  where
    bounce_inc_le_150_check :
        ((List.range 256).all fun n =>
          let b := BitVec.ofNat 8 n
          (if (99#64).ule (BitVec.zeroExtend 64 b) = true then 150#8 else b + 1#8).toNat ≤ 150) = true := by
      decide +kernel
    bounce_inc_le_150 (b : BitVec 8) :
        (if (99#64).ule (BitVec.zeroExtend 64 b) = true then 150#8 else b + 1#8).toNat ≤ 150 := by
      have hb : BitVec.ofNat 8 b.toNat = b := by bv_omega
      have := List.all_eq_true.mp bounce_inc_le_150_check b.toNat (List.mem_range.mpr b.isLt)
      simpa [hb] using this


end CaseStudies.AlloyRlp.Proofs
