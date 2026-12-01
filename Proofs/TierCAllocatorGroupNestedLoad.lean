module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedReady
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage6

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupNestedLoadMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupNestedLoad 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [1772 → 1852, 1916 → 1932]
gen_placed_odd_sites tierCGroupNestedLoadPC26 tierCGroupNestedLoadLib26 tierCGroupNestedLoadTree26
  tierCGroupNestedLoad26_code_eq tierCGroupNestedLoad26_tree_size
  via_placement tierCGroupNestedLoadPl26 tierCGroupNestedLoadPlaceable26 [1784 → 1792, 1920 → 1920]

@[simp, arm64_norm, wp_norm] theorem tierCGroupNestedLoad_ctx [RlpTierCHeapPlaced] :
    tierCGroupNestedLoadPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupNestedLoadPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCGroupNestedLoad_sizeClasses [RlpTierCHeapPlaced] :
    tierCGroupNestedLoadPl26.ρ "__malloc_size_classes" = tierCEnframeStoreAddrs.sizeClasses := by
  have hl : lookupBlockSym "__malloc_size_classes" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupNestedLoadPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupNestedLoadPC26_rebase_fetch_0x6f8 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupNestedLoadPC26.rebase b X).fetch (b + 1784#64) =
      some (.addSubImm .W64 .ADD .x0 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c0#32) (r :=
    { off := 1784, kind := .addLo12, sym := "__malloc_context" }) tierCGroupNestedLoadPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupNestedLoad26_code_eq tierCGroupNestedLoad26_tree_size tierCGroupNestedLoadPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupNestedLoad_ctx] using
      (blk_target_ext_zero (lib := tierCGroupNestedLoadLib26) (pl := tierCGroupNestedLoadPl26)
        (r := { off := 1784, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCGroupNestedLoadPC26_rebase_fetch_0x700 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupNestedLoadPC26.rebase b X).fetch (b + 1792#64) =
      some (.addSubImm .W64 .ADD .x3 .x26
        ((lo12Of tierCEnframeStoreAddrs.sizeClasses).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000343#32) (r :=
    { off := 1792, kind := .addLo12, sym := "__malloc_size_classes" }) tierCGroupNestedLoadPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupNestedLoad26_code_eq tierCGroupNestedLoad26_tree_size tierCGroupNestedLoadPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupNestedLoad_sizeClasses] using
      (blk_target_ext_zero (lib := tierCGroupNestedLoadLib26) (pl := tierCGroupNestedLoadPl26)
        (r := { off := 1792, kind := .addLo12, sym := "__malloc_size_classes" })
        (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCGroupNestedLoadPC26_rebase_fetch_0x780 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupNestedLoadPC26.rebase b X).fetch (b + 1920#64) =
      some (.addSubImm .W64 .ADD .x26 .x26
        ((lo12Of tierCEnframeStoreAddrs.sizeClasses).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x9100035a#32) (r :=
    { off := 1920, kind := .addLo12, sym := "__malloc_size_classes" }) tierCGroupNestedLoadPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupNestedLoad26_code_eq tierCGroupNestedLoad26_tree_size tierCGroupNestedLoadPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupNestedLoad_sizeClasses] using
      (blk_target_ext_zero (lib := tierCGroupNestedLoadLib26) (pl := tierCGroupNestedLoadPl26)
        (r := { off := 1920, kind := .addLo12, sym := "__malloc_size_classes" })
        (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem split_m32_b0 (m v : BitVec 64) (R : SepProp) :
    (((m + 32#64) ↦₆₄ v) ∗ R) =
      (((m + 32#64) ↦₈ v.extractLsb' 0 8) ∗
       ((m + 33#64) ↦₈ v.extractLsb' 8 8) ∗
       ((m + 34#64) ↦₁₆ v.extractLsb' 16 16) ∗
       ((m + 36#64) ↦₃₂ v.extractLsb' 32 32) ∗ R) := by
  have h33 : m + 32#64 + 1#64 = m + 33#64 := by bv_omega
  have he0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by bv_bits
  have he1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by bv_bits
  rw [split_m32 m v R, pointsTo16_split8 (m + 32#64), h33, he0, he1]
  simp only [sepConj_assoc]

private theorem pIdx_bit31_false {pIdx : Nat} (h : pIdx ≤ 31) (x0 : BitVec 64)
    (hw0 : BitVec.setWidth 32 x0 = BitVec.ofNat 32 pIdx) :
    x0.getLsbD 31 = false := by
  have h1 : x0.getLsbD 31 = (BitVec.setWidth 32 x0).getLsbD 31 := by bv_bits
  have h2 : (BitVec.ofNat 32 pIdx).ult (1#32 <<< 31) = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    change pIdx % (2 ^ 32) < 2 ^ 31
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (BitVec.ofNat 32 pIdx).getLsbD 31 = false := by revert h2; bv_robdd
  rw [h1, hw0, h3]

private theorem sxtw_ofNat_lt31 {n : Nat} (h : n ≤ 65536) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have hlt : (BitVec.ofNat 32 n).ult (1#32 <<< 31) = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    change n % (2 ^ 32) < 2 ^ 31
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hse : BitVec.signExtend 64 (BitVec.ofNat 32 n) =
      BitVec.zeroExtend 64 (BitVec.ofNat 32 n) := by revert hlt; bv_robdd
  rw [hse]; bv_omega

private theorem sbfm_sxtw_eq (v : BitVec 64) :
    (v >>> 0 &&& 0xffffffff#64 |||
      (if v.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        0xffffffff00000000#64) =
      BitVec.signExtend 64 (BitVec.setWidth 32 v) := by
  bv_robdd

private theorem sbfm_sxtw_ofNat {n : Nat} (h : n ≤ 65536) (v : BitVec 64)
    (hw : BitVec.setWidth 32 v = BitVec.ofNat 32 n) :
    (v >>> 0 &&& 0xffffffff#64 |||
      (if v.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        0xffffffff00000000#64) = BitVec.ofNat 64 n := by
  rw [sbfm_sxtw_eq, hw]
  exact sxtw_ofNat_lt31 h

private theorem sbfm_sxtw_simp (v : BitVec 64) :
    (v &&& 0xffffffff#64 |||
      (if v.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        0xffffffff00000000#64) =
      BitVec.signExtend 64 (BitVec.setWidth 32 v) := by
  bv_robdd

private theorem zext64_mask31_eq_zext32 (b : BitVec 8) :
    BitVec.zeroExtend 64 b &&& 31#64 =
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b &&& 0x1f#32) := by
  bv_robdd

private theorem mask_f000_shr12 (w : BitVec 64) :
    (w &&& 0xfffffffffffff000#64) >>> 12 = w >>> 12 := by
  bv_robdd

private theorem w5_sub4_eq {sc : Nat} (hsc : sc ≤ 24) :
    (BitVec.setWidth 32 (BitVec.ofNat 16 (sizeClass sc)) <<< 4) - 4#32 =
      BitVec.ofNat 32 (slotStride sc - 4) := by
  have ⟨hlo, _⟩ := sizeClass_bounds (by omega : sc < 48)
  have hhi := slotStride_le_2336_of_le_24 hsc
  have hstr : slotStride sc = 16 * sizeClass sc := rfl
  bv_omega

private theorem ubfiz_stride_eq {sc : Nat} (hsc : sc ≤ 24) :
    (BitVec.setWidth 64 (BitVec.ofNat 16 (sizeClass sc)) &&& 65535#64) <<< 4 =
      BitVec.ofNat 64 (slotStride sc) := by
  have hmask : ∀ x : BitVec 16, BitVec.setWidth 64 x &&& 65535#64 = BitVec.zeroExtend 64 x := by
    intro x; bv_robdd
  rw [hmask]
  have ⟨hlo, _⟩ := sizeClass_bounds (by omega : sc < 48)
  have hhi := slotStride_le_2336_of_le_24 hsc
  have hstr : slotStride sc = 16 * sizeClass sc := rfl
  bv_omega

private theorem zext32_ofNat_lt32 {n : Nat} (h : n ≤ 65536) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  bv_omega

private theorem maplen_stride_calc {pg : GroupDesc}
    (hLast : pg.lastIdx ≤ 31) (hSc : pg.sc < 64) (hMap : pg.maplen < 2 ^ 52)
    (hMapPos : 0 < pg.maplen) (hMapBound : pg.maplen * 4096 ≤ 2 ^ 48) :
    (pg.packedWord &&& 0xfffffffffffff000#64) - 16#64 =
      BitVec.ofNat 64 (pg.maplen * 4096 - 16) := by
  have ⟨_, _, hm, _⟩ := GroupDesc.packedWord_fields pg hLast hSc hMap
  have hmask : pg.packedWord &&& 0xfffffffffffff000#64 = (pg.packedWord >>> 12) <<< 12 := by
    bv_bits
  have hsh : BitVec.ofNat 64 pg.maplen <<< 12 = BitVec.ofNat 64 (pg.maplen * 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pg.maplen < 2 ^ 64),
        Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : pg.maplen * 2 ^ 12 < 2 ^ 64),
        BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pg.maplen * 4096 < 2 ^ 64)]
  rw [hmask, hm, hsh]
  bv_omega

/- Actual successful recursive return through current-context/parent metadata
loads and every singleton-mapped versus ordinary-stride branch. Exact input
memory, physical capacity, parent metadata and caller resources survive. -/
set_option maxHeartbeats 800000 in
theorem tierCAllocatorVm_group_nested_load [RlpTierCHeapPlaced]
    (s : State) (mmapCnt : BitVec 32) (pSc pIdx : Nat) (pg : GroupDesc) (Frame : SepProp)
    (hpSc24 : pSc ≤ 24) (hpIdx31 : pIdx ≤ 31)
    (hpgSc : pg.sc = pSc) (hpgLast : pg.lastIdx ≤ 31) (hpgMap : pg.maplen < 2 ^ 52)
    (hpgNested : pg.maplen = 0 → 1 ≤ pg.lastIdx)
    (hpgMapBound : 0 < pg.maplen → pg.maplen * 4096 ≤ 2 ^ 48)
    (hpc : s.pc = tierCGroupNestedLoadPl26.base + 1772#64) (hrun : s.status = .Running)
    (hw0 : s.readReg32 .x0 = BitVec.ofNat 32 pIdx)
    (hw25 : s.readReg32 .x25 = BitVec.ofNat 32 pSc)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx26 : s.readReg64 .x26 = Obj.pageOf tierCEnframeStoreAddrs.sizeClasses) :
    let Pre :=
      ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ mmapCnt) ∗
      ((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * pSc)) ↦₆₄ pg.metaPtr) ∗
      (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
      (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame
    SepWP (tierCGroupNestedLoadPC26.rebase tierCGroupNestedLoadPl26.base (fun _ => none))
      (tierCGroupNestedLoadPl26.base + 1936#64) s Pre
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        sf.readReg64 .x2 = BitVec.zeroExtend 64 mmapCnt ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4) ∧
        sf.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        sf.readReg64 .x6 = BitVec.ofNat 64 pg.stride ∧
        sf.readReg64 .x7 = pg.metaPtr ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x7 → r ≠ .x25 → r ≠ .x26 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = Pre)
      (fun _ => ⌜False⌝) := by
  intro Pre
  have hpSc48 : pSc < 48 := by omega
  have hpStrHi := slotStride_le_2336_of_le_24 hpSc24
  have hbit31 : (s.readReg64 (Reg.gpr 0#5)).getLsbD 31 = false :=
    pIdx_bit31_false hpIdx31 (s.readReg64 .x0) hw0
  have hsx25 := sbfm_sxtw_ofNat (by omega : pSc ≤ 65536) (s.readReg64 (Reg.gpr 25#5)) hw25
  have hActAddr := ctx_off_active (ctxAddr := tierCEnframeStoreAddrs.ctx) hpSc48
  have hScAddr : tierCEnframeStoreAddrs.sizeClasses + (BitVec.ofNat 64 pSc <<< 1) =
      tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * pSc) := by
    have : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) := by bv_omega
    rw [this]
  obtain ⟨RestSc, hSplitSc⟩ := split_sizeClass_ro tierCEnframeStoreAddrs.sizeClasses hpSc48
    ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame)
  have hMetaSplit : ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) =
      ((pg.metaPtr ↦₆₄ pg.prev) ∗ ((pg.metaPtr + 8#64) ↦₆₄ pg.next) ∗
       ((pg.metaPtr + 16#64) ↦₆₄ pg.mem) ∗ ((pg.metaPtr + 24#64) ↦₃₂ pg.availMask) ∗
       ((pg.metaPtr + 28#64) ↦₃₂ pg.freedMask) ∗
       ((pg.metaPtr + 32#64) ↦₆₄ pg.packedWord) ∗ Frame) := by
    rw [GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
  have ⟨_, hb0_last⟩ := GroupDesc.packedWord_byte0 pg hpgLast
  have ⟨_, _, hpf_map, hpf_sc16⟩ :=
    GroupDesc.packedWord_fields pg hpgLast (by omega) hpgMap
  refine SepWP.seq (mid := tierCGroupNestedLoadPl26.base + 1828#64)
    (Mid := fun s1 P1 =>
      (s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ PureStatePres s s1 ∧ s1.mem = s.mem ∧ s1.physMemAvail = s.physMemAvail ∧
        s1.readReg64 .x1 = BitVec.ofNat 64 pIdx ∧
        s1.readReg64 .x2 = BitVec.zeroExtend 64 mmapCnt ∧
        s1.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4) ∧
        s1.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4) ∧
        s1.readReg64 .x7 = pg.metaPtr ∧
        s1.readReg64 .x26 = Obj.pageOf tierCEnframeStoreAddrs.sizeClasses ∧
        s1.pstate.z = decide (pg.lastIdx = 0) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 →
          r ≠ .x7 → r ≠ .x25 → s1.readReg64 r = s.readReg64 r)) ∧
      P1 = Pre) ?_ ?_
  · conv =>
      arg 4; dsimp only [Pre]
      rw [hSplitSc, hMetaSplit, split_m32_b0 pg.metaPtr pg.packedWord Frame]
    wp_steps
    refine SepWP.done rfl (by simp [hrun])
      ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp; change BitVec.zeroExtend 64 (s.readReg32 .x0) = _
      rw [hw0]; exact zext32_ofNat_lt32 (by omega)
    · simp
    · rw [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_same _ _ _ (by decide) (by decide), sbfm_sxtw_eq]
      simp [w5_sub4_eq hpSc24]
      exact sxtw_ofNat_lt31 (by omega)
    · simp [State.readReg32, w5_sub4_eq hpSc24]
    · simp
    · simp [hx26]
    · simp
      have hb0_64 : BitVec.zeroExtend 64 (pg.packedWord.extractLsb' 0 8) &&& 31#64 =
          BitVec.ofNat 64 pg.lastIdx := by
        rw [zext64_mask31_eq_zext32, hb0_last]
        exact zext32_ofNat_lt32 (by omega)
      rw [hb0_64]
      by_cases h0 : pg.lastIdx = 0
      · rw [h0]; rfl
      · simp only [h0, decide_false, beq_eq_false_iff_ne]
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.lastIdx < 2 ^ 64)] at ht
        exact h0 ht
    · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr7 hr25
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr1,
        State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
        State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5,
        State.readReg64_writeReg64_ne _ _ _ _ hr7, State.readReg64_writeReg64_ne _ _ _ _ hr25]
    · dsimp only [Pre]
      rw [← split_m32_b0 pg.metaPtr pg.packedWord Frame, ← hMetaSplit]
      have hRew : (((tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * pSc)) ↦₁₆ᵣ
            BitVec.ofNat 16 (sizeClass pSc)) ∗ RestSc ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) =
          ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) := by
        simpa only [sepConj_assoc] using hSplitSc.symm
      exact congrArg (_ ∗ ·) (congrArg (_ ∗ ·) hRew)
  · intro s1 P1 hpc1 hrun1
      ⟨⟨hsp1, hal1, hpsp1, hmem1, hphys1, hx1_1, hx2_1, hx3_1, hw5_1, hx7_1, hx26_1, hz1, hregs1⟩, hP1⟩
    subst hP1
    by_cases hLast0 : pg.lastIdx = 0
    · have hMapPos : 0 < pg.maplen :=
        Nat.pos_of_ne_zero fun hm0 => by have := hpgNested hm0; omega
      have hcond_ne : ConditionHolds CondCode.NE s1.pstate = false := by
        simp [ConditionHolds, hz1, hLast0]
      have htst_map : (pg.packedWord &&& 0xfffffffffffff000#64 == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0
        have hsh := mask_f000_shr12 pg.packedWord
        rw [h0] at hsh
        have hm0 : BitVec.ofNat 64 pg.maplen = 0#64 := hpf_map.symm.trans hsh.symm
        have ht := congrArg BitVec.toNat hm0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pg.maplen < 2 ^ 64)] at ht
        change pg.maplen = 0 at ht
        omega
      have hStrEq : pg.stride = pg.maplen * 4096 - 16 := by
        simp [GroupDesc.stride, hLast0, hMapPos]
      conv => arg 4; dsimp only [Pre]; rw [hMetaSplit]
      wp_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simp [hrun1], hsp1, by simpa [State.spAligned] using hal1, hpsp1, hmem1, hphys1,
         by simp [hx1_1], by simp [hx2_1], by simp [hx3_1],
         by simp [State.readReg32]; exact hw5_1,
         ?_, by simp [hx7_1], ?_, ?_⟩
      · simp [hStrEq, maplen_stride_calc hpgLast (by omega) hpgMap hMapPos (hpgMapBound hMapPos)]
      · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr25 _
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr6]
        exact hregs1 r hr0 hr1 hr2 hr3 hr4 hr5 hr7 hr25
      · dsimp only [Pre]; rw [← hMetaSplit]
    · have hcond_ne : ConditionHolds CondCode.NE s1.pstate = true := by
        simp [ConditionHolds, hz1, hLast0]
      have hStrEq : pg.stride = slotStride pSc := by
        simp [GroupDesc.stride, hLast0, hpgSc]
      have hubfx : (BitVec.zeroExtend 64 (pg.packedWord.extractLsb' 0 16) >>> 6) &&& 63#64 =
          BitVec.ofNat 64 pSc := by
        rw [← hpgSc]; exact hpf_sc16
      conv =>
        arg 4; dsimp only [Pre]
        rw [hSplitSc, hMetaSplit, split_m32 pg.metaPtr pg.packedWord Frame]
      wp_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simp [hrun1], hsp1, by simpa [State.spAligned] using hal1, hpsp1, hmem1, hphys1,
         by simp [hx1_1], by simp [hx2_1], by simp [hx3_1],
         by simp [State.readReg32]; exact hw5_1,
         ?_, by simp [hx7_1], ?_, ?_⟩
      · simp [hStrEq]; exact ubfiz_stride_eq hpSc24
      · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr25 hr26
        simp only [State.readReg64_setPC,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr6,
          State.readReg64_writeReg64_ne _ _ _ _ hr26]
        exact hregs1 r hr0 hr1 hr2 hr3 hr4 hr5 hr7 hr25
      · dsimp only [Pre]
        rw [← split_m32 pg.metaPtr pg.packedWord Frame, ← hMetaSplit]
        have hRew : (((tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * pSc)) ↦₁₆ᵣ
              BitVec.ofNat 16 (sizeClass pSc)) ∗ RestSc ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) =
            ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ Frame) := by
          simpa only [sepConj_assoc] using hSplitSc.symm
        exact congrArg (_ ∗ ·) (congrArg (_ ∗ ·) hRew)


end CaseStudies.AlloyRlp.Proofs
