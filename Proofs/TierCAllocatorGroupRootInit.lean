/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootMapCore
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootAllocate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupInitMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupInit 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [1112 → 1184]

@[simp, arm64_norm, wp_norm] theorem tierCGroupInit_context [RlpTierCHeapPlaced] :
    tierCGroupInitPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupInitPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupInitPC26_rebase_fetch_0x46c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupInitPC26.rebase b X).fetch (b + 1132#64) =
      some (.addSubImm .W64 .ADD .x4 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c4#32) (r :=
    { off := 1132, kind := .addLo12, sym := "__malloc_context" }) tierCGroupInitPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupInit26_code_eq tierCGroupInit26_tree_size tierCGroupInitPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupInit_context] using
      (blk_target_ext_zero (lib := tierCGroupInitLib26) (pl := tierCGroupInitPl26)
        (r := { off := 1132, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem root_clamp_check :
    ((List.range 256).all fun q =>
      ((List.range 32).all fun cm1 =>
        let c := cm1 + 1
        let w1 := BitVec.setWidth 32 (BitVec.ofNat 64 q) - 1#32
        let w20 := BitVec.setWidth 32 (BitVec.ofNat 64 c)
        let w2 := w20 - 1#32
        let w1' := if w1.slt w20 then w1 else w2
        let w1'' := if (0#32).sle w1' then w1' else 0#32
        BitVec.setWidth 64 w1'' == BitVec.ofNat 64 (min (q - 1) (c - 1)))) = true := by
  decide +kernel

private theorem root_clamp_eq {q cnt_f : Nat} (hq : q < 256) (hlo : 1 ≤ cnt_f) (hhi : cnt_f ≤ 32) :
    let w1 := BitVec.setWidth 32 (BitVec.ofNat 64 q) - 1#32
    let w20 := BitVec.setWidth 32 (BitVec.ofNat 64 cnt_f)
    let w2 := w20 - 1#32
    let w1' := if w1.slt w20 then w1 else w2
    let w1'' := if (0#32).sle w1' then w1' else 0#32
    BitVec.setWidth 64 w1'' = BitVec.ofNat 64 (min (q - 1) (cnt_f - 1)) := by
  have h1 := List.all_eq_true.mp root_clamp_check q (List.mem_range.mpr hq)
  have h2 := List.all_eq_true.mp h1 (cnt_f - 1) (List.mem_range.mpr (by omega))
  have hc : cnt_f - 1 + 1 = cnt_f := by omega
  rw [hc, beq_iff_eq] at h2; exact h2

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_root_init [RlpTierCHeapPlaced]
    (s : State) (m mb : BitVec 64) (mmapCtr : BitVec 32)
    (sc cnt_f maplen : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hlo : 1 ≤ cnt_f) (hhi : cnt_f ≤ 32)
    (hMapLo : 1 ≤ maplen) (hMapHi : maplen ≤ 256)
    (hMbNeg1 : mb ≠ BitVec.allOnes 64)
    (hpc : s.pc = tierCGroupInitPl26.base + 1112#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = mb) (hx19 : s.readReg64 .x19 = m)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt_f)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 (maplen * 4096)) :
    let lastIdx := cnt_f - 1
    let activeIdx := min (4080 / slotStride sc - 1) (cnt_f - 1)
    SepWP (tierCGroupInitPC26.rebase tierCGroupInitPl26.base (fun _ => none)) (tierCGroupInitPl26.base + 1188#64) s
      (((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ mmapCtr) ∗ ((m + 32#64) ↦₆₄ 0#64) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧ PureStatePres s sf ∧
        sf.readReg64 .x0 = mb ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 activeIdx ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 lastIdx ∧
        sf.readReg64 .x28 = BitVec.ofNat 64 (lastIdx + 1) ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x26 → r ≠ .x28 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = (((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ (mmapCtr + 1#32)) ∗
               ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12)) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro lastIdx activeIdx
  have ⟨hsLo, hsHi⟩ := slotStride_bounds_48 hsc
  have hqLt : 4080 / slotStride sc < 256 := Nat.div_lt_of_lt_mul (by omega)
  have hsNe0 : BitVec.ofNat 64 (slotStride sc) ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at ht; change slotStride sc % 2 ^ 64 = 0 at ht
    rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hMapSh : BitVec.ofNat 64 (maplen * 4096) >>> 12 = BitVec.ofNat 64 maplen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    change (maplen * 4096 % 2 ^ 64) / 4096 = maplen % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : maplen * 4096 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : maplen < 2 ^ 64), Nat.mul_div_cancel _ (by omega)]
  have hMapHi52 : BitVec.ofNat 64 maplen &&& BitVec.ofNat 64 (2 ^ 52 - 1) = BitVec.ofNat 64 maplen := by
    apply BitVec.eq_of_toNat_eq
    change (maplen % 2 ^ 64) &&& (2 ^ 52 - 1) = maplen % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : maplen < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 52,
        Nat.mod_eq_of_lt (by omega : maplen < 2 ^ 52)]
  have hDiv : (4080#64 / BitVec.ofNat 64 (slotStride sc)) = BitVec.ofNat 64 (4080 / slotStride sc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    change (4080 / (slotStride sc % (2 ^ 64))) = (4080 / slotStride sc) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : slotStride sc < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4080 / slotStride sc < 2 ^ 64)]
  have hClamp := root_clamp_eq hqLt hlo hhi
  dsimp only at hClamp
  have hwQ : BitVec.setWidth 32 (BitVec.ofNat 64 (4080 / slotStride sc)) =
      BitVec.ofNat 32 (4080 / slotStride sc) := by bv_omega
  have hwC : BitVec.setWidth 32 (BitVec.ofNat 64 cnt_f) = BitVec.ofNat 32 cnt_f := by bv_omega
  have hwC1 : BitVec.ofNat 32 cnt_f - 1#32 = BitVec.ofNat 32 (cnt_f - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (2 ^ 32 - 1 + cnt_f % 2 ^ 32) % 2 ^ 32 = (cnt_f - 1) % 2 ^ 32
    rw [Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 32),
        show (2 ^ 32 - 1 + cnt_f) % 2 ^ 32 = cnt_f - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  rw [hwQ, hwC, hwC1] at hClamp
  have h31 : (BitVec.ofNat 64 cnt_f)[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    change Nat.testBit (cnt_f % 2 ^ 64) 31 = false
    rw [Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 64)]
    exact Nat.testBit_lt_two_pow (by omega : cnt_f < 2 ^ 31)
  wp_steps
  wp_if hneg1
  · exfalso; apply hMbNeg1
    have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    apply BitVec.eq_of_toNat_eq; rw [hall]
    have ht := congrArg BitVec.toNat hneg1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    change (mb.toNat + 1) % 2 ^ 64 = 0 at ht; omega
  · wp_steps 8
    wp_str64_perm m1 hm1
    wp_steps 6
    wp_str32_perm m2 hm2
    wp_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨by simp [hrun], by simp, by simp [State.spAligned],
      hm2.trans hm1, rfl, psp_rfl, by simpa using hx0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [activeIdx, hsNe0, hDiv, hwQ] using hClamp
    · simp [lastIdx]; bv_omega
    · simp [lastIdx, h31]
      rw [show cnt_f - 1 + 1 = cnt_f by omega]
      apply BitVec.eq_of_toNat_eq
      change (cnt_f % 2 ^ 64) &&& (2 ^ 32 - 1) = cnt_f % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 32)]
    · intro r r1 r2 r3 r4 r26 r28
      simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r2,
        State.readReg64_writeReg64_ne _ _ _ _ r3, State.readReg64_writeReg64_ne _ _ _ _ r4,
        State.readReg64_writeReg64_ne _ _ _ _ r26, State.readReg64_writeReg64_ne _ _ _ _ r28]
    · congr 2


end CaseStudies.AlloyRlp.Proofs
