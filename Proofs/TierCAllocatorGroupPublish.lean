module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootInit
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotEntry
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupPubMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupPub 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [576 → 592, 1188 → 1316, 2252 → 2276, 2320 → 2340]
gen_placed_odd_sites tierCGroupPubPC26 tierCGroupPubLib26 tierCGroupPubTree26
  tierCGroupPub26_code_eq tierCGroupPub26_tree_size
  via_placement tierCGroupPubPl26 tierCGroupPubPlaceable26 [1188 → 1188]

@[simp, arm64_norm, wp_norm] theorem tierCGroupPub_context [RlpTierCHeapPlaced] :
    tierCGroupPubPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupPubPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupPubPC26_rebase_fetch_0x4a4 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupPubPC26.rebase b X).fetch (b + 1188#64) =
      some (.addSubImm .W64 .ADD .x22 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002d6#32) (r :=
    { off := 1188, kind := .addLo12, sym := "__malloc_context" }) tierCGroupPubPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupPub26_code_eq tierCGroupPub26_tree_size tierCGroupPubPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupPub_context] using
      (blk_target_ext_zero (lib := tierCGroupPubLib26) (pl := tierCGroupPubPl26)
        (r := { off := 1188, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem pub_avail_eq {idx : Nat} (h : idx ≤ 31) :
    2#32 <<< ((BitVec.setWidth 32 (BitVec.ofNat 64 idx)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 idx := by
  have hw : BitVec.setWidth 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by bv_omega
  have hi : (BitVec.ofNat 32 idx).toNat = idx := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hw, BitVec.shiftLeft_eq', hi, Nat.mod_eq_of_lt (by omega)]

private theorem pub_not32 (x : BitVec 32) :
    BitVec.truncate 32 (~~~BitVec.zeroExtend 64 x) = ~~~x := by bv_robdd

private theorem pub_packed_parts (vL vS vM m5 m12 : BitVec 64)
    (hm5 : m5 = 32#64 ||| (32#64 <<< 32))
    (hm12 : m12 = (~~~0xfff#32).zeroExtend 64 ||| ((~~~0xfff#32).zeroExtend 64 <<< 32)) :
    let w64 := vM <<< 12
    let p := (vL &&& 0x1f#64) ||| (1#64 <<< 5) ||| ((vS &&& 0x3f#64) <<< 6) ||| w64
    BitVec.truncate 16
      (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 vL) &&& 31#64 ||| m5) |||
       BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 vS) &&& 63#64) <<< 6 |||
       BitVec.setWidth 32 (BitVec.zeroExtend 64 (w64.extractLsb' 0 16) &&& m12)) =
      p.extractLsb' 0 16 ∧
    w64.extractLsb' 16 16 = p.extractLsb' 16 16 ∧
    w64.extractLsb' 32 32 = p.extractLsb' 32 32 := by
  subst hm5 hm12; dsimp only; refine ⟨by bv_robdd, by bv_robdd, by bv_robdd⟩

private theorem pub_actB_mask (b8 : BitVec 8) (m31 : BitVec 64) (hm31 : m31 = ~~~31#64)
    {activeIdx : Nat} (hAct : activeIdx ≤ 31) :
    (BitVec.zeroExtend 8
      (BitVec.zeroExtend 64 b8 &&& m31 |||
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 activeIdx)) >>> 0 &&& 31#64) &&&
      31#8).toNat = activeIdx := by
  subst hm31
  have hb : (BitVec.zeroExtend 8
      (BitVec.zeroExtend 64 b8 &&& (~~~31#64) |||
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 activeIdx)) >>> 0 &&& 31#64) &&&
      31#8) = (BitVec.ofNat 64 activeIdx).truncate 8 &&& 31#8 := by bv_robdd
  have htr : (BitVec.ofNat 64 activeIdx).truncate 8 = BitVec.ofNat 8 activeIdx := by bv_omega
  have ha : (BitVec.ofNat 8 activeIdx &&& 31#8) = BitVec.ofNat 8 activeIdx := by
    apply BitVec.eq_of_toNat_eq
    change ((activeIdx % 256) &&& 31) = activeIdx % 256
    rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod _ 5]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hb, htr, ha, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem spAligned_of_sub96 {s : State} {sp0 : BitVec 64}
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true) :
    (sp0 &&& 15#64 == 0#64) = true := by
  simp only [State.spAligned, hsp] at hsAl; revert hsAl; bv_robdd

theorem ctx_off_active {ctxAddr : BitVec 64} {sc : Nat} (hsc : sc < 48) :
    ctxAddr + ((BitVec.ofNat 64 sc + 10#64) <<< 3) =
      ctxAddr + 80#64 + BitVec.ofNat 64 (8 * sc) := by
  have h2 : BitVec.ofNat 64 (8 * sc) = (BitVec.ofNat 64 sc) <<< 3#64 := by
    apply BitVec.eq_of_toNat_eq
    change (8 * sc) % (2 ^ 64) = ((sc % (2 ^ 64)) <<< 3) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.shiftLeft_eq]
    congr 1; omega
  have hsh : ((BitVec.ofNat 64 sc + 10#64) <<< 3) =
      80#64 + ((BitVec.ofNat 64 sc) <<< 3#64) := by bv_robdd
  rw [h2, hsh]; bv_omega

theorem ctx_off_usage {ctxAddr : BitVec 64} {sc : Nat} (hsc : sc < 48) :
    ctxAddr + ((BitVec.ofNat 64 sc + 58#64) <<< 3) =
      ctxAddr + 464#64 + BitVec.ofNat 64 (8 * sc) := by
  have h2 : BitVec.ofNat 64 (8 * sc) = (BitVec.ofNat 64 sc) <<< 3#64 := by
    apply BitVec.eq_of_toNat_eq
    change (8 * sc) % (2 ^ 64) = ((sc % (2 ^ 64)) <<< 3) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64), Nat.shiftLeft_eq]
    congr 1; omega
  have hsh : ((BitVec.ofNat 64 sc + 58#64) <<< 3) =
      464#64 + ((BitVec.ofNat 64 sc) <<< 3#64) := by bv_robdd
  rw [h2, hsh]; bv_omega

theorem split_m32 (m v : BitVec 64) (R : SepProp) :
    (((m + 32#64) ↦₆₄ v) ∗ R) =
      (((m + 32#64) ↦₁₆ v.extractLsb' 0 16) ∗
       ((m + 34#64) ↦₁₆ v.extractLsb' 16 16) ∗
       ((m + 36#64) ↦₃₂ v.extractLsb' 32 32) ∗ R) := by
  have h1 : m + 32#64 + 2#64 = m + 34#64 := by bv_omega
  have h2 : m + 32#64 + 4#64 = m + 36#64 := by bv_omega
  have he1 : (v.extractLsb' 0 32).extractLsb' 0 16 = v.extractLsb' 0 16 := by bv_robdd
  have he2 : (v.extractLsb' 0 32).extractLsb' 16 16 = v.extractLsb' 16 16 := by bv_robdd
  rw [pointsTo64_split32 (m + 32#64) v, pointsTo32_split16 (m + 32#64), h1, h2, he1, he2]
  simp only [sepConj_assoc]

private theorem fold_m32_pub (m : BitVec 64) (lastIdx sc maplen : Nat)
    (m5 m12 : BitVec 64) (hm5 : m5 = 32#64 ||| (32#64 <<< 32))
    (hm12 : m12 = (~~~0xfff#32).zeroExtend 64 ||| ((~~~0xfff#32).zeroExtend 64 <<< 32))
    (R : SepProp) :
    let vL := BitVec.ofNat 64 lastIdx
    let vS := BitVec.ofNat 64 sc
    let vM := BitVec.ofNat 64 maplen
    let w64 := vM <<< 12
    let p := (vL &&& 0x1f#64) ||| (1#64 <<< 5) ||| ((vS &&& 0x3f#64) <<< 6) ||| w64
    (((m + 32#64) ↦₁₆ BitVec.truncate 16
        (BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 vL) &&& 31#64 ||| m5) |||
         BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.setWidth 32 vS) &&& 63#64) <<< 6 |||
         BitVec.setWidth 32 (BitVec.zeroExtend 64 (w64.extractLsb' 0 16) &&& m12))) ∗
     ((m + 34#64) ↦₁₆ w64.extractLsb' 16 16) ∗
     ((m + 36#64) ↦₃₂ w64.extractLsb' 32 32) ∗ R) =
      (((m + 32#64) ↦₆₄ p) ∗ R) := by
  intro vL vS vM w64 p
  have ⟨h0, h1, h2⟩ := pub_packed_parts vL vS vM m5 m12 hm5 hm12
  rw [h0, h1, h2, ← split_m32 m p R]

set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_publish_core [RlpTierCHeapPlaced]
    (s : State) (sp0 ret_pc m mb useOld m16 mb0 : BitVec 64)
    (m24 m28 : BitVec 32) (b8Old : BitVec 8)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 : BitVec 64)
    (sc activeIdx lastIdx maplen : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hLast31 : lastIdx ≤ 31) (hActLe : activeIdx ≤ lastIdx)
    (hpc : s.pc = tierCGroupPubPl26.base + 1188#64)
    (hrun : s.status = .Running) (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx19 : s.readReg64 .x19 = m) (hx0 : s.readReg64 .x0 = mb)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 activeIdx)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 lastIdx)
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 (lastIdx + 1)) :
    let w64 := BitVec.ofNat 64 maplen <<< 12
    let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
    let packedW : BitVec 64 :=
      (((BitVec.ofNat 64 lastIdx &&& 0x1f#64) ||| (1#64 <<< 5)) |||
        ((BitVec.ofNat 64 sc &&& 0x3f#64) <<< 6) ||| w64)
    SepWP (tierCGroupPubPC26.rebase tierCGroupPubPl26.base (fun _ => none)) ret_pc s
      (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗
       ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
       (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ m16) ∗
       ((m + 24#64) ↦₃₂ m24) ∗ ((m + 28#64) ↦₃₂ m28) ∗
       ((m + 32#64) ↦₁₆ w64.extractLsb' 0 16) ∗
       ((m + 34#64) ↦₁₆ w64.extractLsb' 16 16) ∗
       ((m + 36#64) ↦₃₂ w64.extractLsb' 32 32) ∗
       (mb ↦₆₄ mb0) ∗ ((mb + 8#64) ↦₈ b8Old) ∗
       ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
       ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
       ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
       ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
       ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
       ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = sp0 ∧ sf.spAligned = true ∧
        PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .x30 = ret_pc ∧
        ∃ actB : BitVec 8, (actB &&& 0x1f#8).toNat = activeIdx ∧
          P_f = (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗
            ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄
              (useOld + BitVec.ofNat 64 (lastIdx + 1))) ∗
            (m ↦₆₄ m) ∗ ((m + 8#64) ↦₆₄ m) ∗ ((m + 16#64) ↦₆₄ mb) ∗
            ((m + 24#64) ↦₃₂ (initAvail - 1#32)) ∗
            ((m + 28#64) ↦₃₂ ((2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail)) ∗
            ((m + 32#64) ↦₆₄ packedW) ∗
            (mb ↦₆₄ m) ∗ ((mb + 8#64) ↦₈ actB) ∗
            ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
            ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
            ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
            ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
            ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
            ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro w64 initAvail packedW
  have hoff_u := ctx_off_usage (ctxAddr := tierCEnframeStoreAddrs.ctx) hsc
  have hoff_a := ctx_off_active (ctxAddr := tierCEnframeStoreAddrs.ctx) hsc
  have hAl0 := spAligned_of_sub96 hsp hsAl
  wp_steps 10
  wp_str64_perm m1 hm1
  wp_str32_perm m2 hm2
  wp_step
  wp_str64_perm m3 hm3
  wp_steps 4
  wp_str32_perm m4 hm4
  wp_str64_perm m5 hm5
  wp_steps 3
  wp_str8_perm m6 hm6
  wp_steps 6
  wp_str32_perm m7 hm7
  wp_str16_perm m8 hm8
  wp_steps 6
  wp_stp64_perm m9 hm9
  wp_step
  wp_str64_perm m10 hm10
  wp_steps
  have hAct31 : activeIdx ≤ 31 := Nat.le_trans hActLe hLast31
  have hav := pub_avail_eq hAct31
  have hlsh := pub_avail_eq hLast31
  refine SepWP.done rfl ?_ ?_
  · simp [hrun]
  · refine ⟨by simp [hrun], by simp, by simpa [State.spAligned] using hAl0, psp_rfl,
      hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))),
      rfl, by simp [calleeSavedVRegs],
      by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp,
      _, pub_actB_mask b8Old _ rfl hAct31, ?_⟩
    dsimp only [w64, initAvail, packedW]
    rw [hav, hlsh, pub_not32]
    refine congrArg (_ ∗ ·) (congrArg (_ ∗ ·) (congrArg (_ ∗ ·) (congrArg (_ ∗ ·)
      (congrArg (_ ∗ ·) (congrArg (_ ∗ ·) (congrArg (_ ∗ ·) ?_))))))
    exact fold_m32_pub m lastIdx sc maplen _ _ rfl rfl _


theorem tierCAllocatorVm_group_publish [RlpTierCHeapPlaced]
    {s : State}
    (sp0 ret_pc m mb useOld m16 mb0 : BitVec 64)
    (m24 m28 : BitVec 32) (b8Old : BitVec 8)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 : BitVec 64)
    (sc activeIdx lastIdx maplen : Nat)
    (pm : Option (BitVec 64)) (ncap : Nat) (fzero : Bool)
    (Frame : SepProp) (oom : State → SepProp)
    (hsc : sc < 48) (hLast31 : lastIdx ≤ 31) (hActLe : activeIdx ≤ lastIdx)
    (hpc : s.pc = tierCGroupPubPl26.base + 1188#64)
    (hrun : s.status = .Running) (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx19 : s.readReg64 .x19 = m) (hx0 : s.readReg64 .x0 = mb)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 activeIdx)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 lastIdx)
    (hx28 : s.readReg64 .x28 = BitVec.ofNat 64 (lastIdx + 1)) :
    SepWP (tierCGroupPubPC26.rebase tierCGroupPubPl26.base (fun _ => none)) ret_pc s
      (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗
       ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
       (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ m16) ∗
       ((m + 24#64) ↦₃₂ m24) ∗ ((m + 28#64) ↦₃₂ m28) ∗
       ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12)) ∗
       (mb ↦₆₄ mb0) ∗ ((mb + 8#64) ↦₈ b8Old) ∗
       ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
       ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
       ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
       ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
       ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
       ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = sp0 ∧ sf.spAligned = true ∧
        PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .x30 = ret_pc ∧
        ∃ actB : BitVec 8, (actB &&& 0x1f#8).toNat = activeIdx ∧
          let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 activeIdx) - 1#32
          let cg : GroupDesc := {
            metaPtr := m, prev := m, next := m, mem := mb,
            availMask := initAvail - 1#32,
            freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail,
            lastIdx := lastIdx, sc := sc, maplen := maplen, activeByte := actB,
            parentMeta := pm, nestedCap := ncap,
            slots := newGroupSlots lastIdx activeIdx, freshZero := fzero }
          P_f = (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗
            ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄
              (useOld + BitVec.ofNat 64 (lastIdx + 1))) ∗
            (m ↦ₛ cg.metaBytes) ∗ (mb ↦₆₄ m) ∗ ((mb + 8#64) ↦₈ actB) ∗
            ((sp0 - 96#64) ↦₆₄ r29) ∗ ((sp0 - 88#64) ↦₆₄ ret_pc) ∗
            ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
            ((sp0 - 64#64) ↦₆₄ r21) ∗ ((sp0 - 56#64) ↦₆₄ r22) ∗
            ((sp0 - 48#64) ↦₆₄ r23) ∗ ((sp0 - 40#64) ↦₆₄ r24) ∗
            ((sp0 - 32#64) ↦₆₄ r25) ∗ ((sp0 - 24#64) ↦₆₄ r26) ∗
            ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28) ∗ Frame))
      oom := by
  conv =>
    arg 4
    simp only [sepConj_assoc]
    rw [split_m32 m (BitVec.ofNat 64 maplen <<< 12)]
  refine SepWP.mono (tierCAllocatorVm_group_publish_core s sp0 ret_pc m mb useOld m16 mb0 m24 m28 b8Old
    r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 sc activeIdx lastIdx maplen Frame
    hsc hLast31 hActLe hpc hrun hsp hsAl
    hx22 hx23 hx21 hx19 hx0 hx1 hx2 hx28) ?_
  intro sf P_f _ _ hpost
  rcases hpost with ⟨h1, h2, h3, hpsp, hperm, hphys, hvr, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, actB, hActB, hPf⟩
  refine ⟨h1, h2, h3, hpsp, hperm, hphys, hvr, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, actB, hActB, ?_⟩
  dsimp only
  rw [GroupDesc.metaBytes_pointsTo m]
  simpa only [GroupDesc.packedWord, sepConj_assoc] using hPf


end CaseStudies.AlloyRlp.Proofs
