module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPublish
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage5

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCGroupNestedMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCGroupNested 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [1636 → 1768]
gen_placed_odd_sites tierCGroupNestedPC26 tierCGroupNestedLib26 tierCGroupNestedTree26
  tierCGroupNested26_code_eq tierCGroupNested26_tree_size
  via_placement tierCGroupNestedPl26 tierCGroupNestedPlaceable26 [1664 → 1680]

@[simp, arm64_norm, wp_norm] theorem tierCGroupNested_sizeClasses [RlpTierCHeapPlaced] :
    tierCGroupNestedPl26.ρ "__malloc_size_classes" = tierCEnframeStoreAddrs.sizeClasses := by
  have hl : lookupBlockSym "__malloc_size_classes" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupNestedPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCGroupNested_debruijnFree [RlpTierCHeapPlaced] :
    tierCGroupNestedPl26.ρ "debruijn32.4681 [musl_heap]" = tierCEnframeStoreAddrs.debruijnFree := by
  have hl : lookupBlockSym "debruijn32.4681 [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCGroupNestedPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCGroupNestedPC26_rebase_fetch_0x690 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupNestedPC26.rebase b X).fetch (b + 1680#64) =
      some (.addSubImm .W64 .ADD .x3 .x26
        ((lo12Of tierCEnframeStoreAddrs.sizeClasses).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000343#32) (r :=
    { off := 1680, kind := .addLo12, sym := "__malloc_size_classes" }) tierCGroupNestedPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupNested26_code_eq tierCGroupNested26_tree_size tierCGroupNestedPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupNested_sizeClasses] using
      (blk_target_ext_zero (lib := tierCGroupNestedLib26) (pl := tierCGroupNestedPl26)
        (r := { off := 1680, kind := .addLo12, sym := "__malloc_size_classes" })
        (sym := "__malloc_size_classes") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCGroupNestedPC26_rebase_fetch_0x688 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCGroupNestedPC26.rebase b X).fetch (b + 1672#64) =
      some (.addSubImm .W64 .ADD .x4 .x4
        ((lo12Of tierCEnframeStoreAddrs.debruijnFree).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000084#32) (r :=
    { off := 1672, kind := .addLo12, sym := "debruijn32.4681 [musl_heap]" }) tierCGroupNestedPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCGroupNested26_code_eq tierCGroupNested26_tree_size tierCGroupNestedPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCGroupNested_debruijnFree] using
      (blk_target_ext_zero (lib := tierCGroupNestedLib26) (pl := tierCGroupNestedPl26)
        (r := { off := 1672, kind := .addLo12, sym := "debruijn32.4681 [musl_heap]" })
        (sym := "debruijn32.4681 [musl_heap]") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem nested_u_bounds {sc cnt' : Nat} (hsc : sc < 48) (hv : ValidNestedCnt sc cnt') :
    let u := cnt' * sizeClass sc
    cnt' * slotStride sc = 16 * u ∧ 2 ≤ u ∧ u ≤ 127 := by
  obtain ⟨hlo, _hhi, hspan, _⟩ := hv
  have hscB := (sizeClass_bounds hsc).1
  have hmul : cnt' * slotStride sc = 16 * (cnt' * sizeClass sc) := by
    unfold slotStride; exact Nat.mul_left_comm cnt' 16 (sizeClass sc)
  have hge2 : 2 ≤ cnt' * sizeClass sc := by
    have : 2 * 1 ≤ cnt' * sizeClass sc := Nat.mul_le_mul hlo hscB
    omega
  refine ⟨hmul, hge2, ?_⟩
  omega

private def checkNestedSizeToClassGrid : Bool :=
  (List.range 128).all fun u =>
    if 10 ≤ u then
      let x0 : BitVec 64 := BitVec.ofNat 64 (u + 1)
      let w0 : BitVec 32 := x0.setWidth 32
      let w5 : BitVec 32 := 0x076be629#32
      let w2a := (w0 >>> 2) ||| (w0 >>> 1)
      let w2b := w2a ||| (w2a >>> 2)
      let w2c := w2b ||| (w2b >>> 4)
      let w2d := w2c ||| (w2c >>> 8)
      let w2e := w2d ||| (w2d >>> 16)
      let w6 := w2e + 1#32
      let p2 := w6 &&& ~~~w2e
      let idxBv := (p2 * w5) >>> 27
      let idx := sizeToClassHashIdx u
      let b8 := debruijn32Table.getD idx 0#8
      let wBase := (BitVec.zeroExtend 32 b8 - 1#32) <<< 2
      let wMid := wBase + 1#32
      let wHi := wBase + 2#32
      let baseSc := (b8.toNat - 1) * 4
      let scMid16 := BitVec.ofNat 16 (sizeClass (baseSc + 1))
      let wSc1 := if (BitVec.zeroExtend 64 scMid16).ult x0 then wHi else wBase
      let sc1 := if u + 1 > sizeClass (baseSc + 1) then baseSc + 2 else baseSc
      let sc1_16 := BitVec.ofNat 16 (sizeClass sc1)
      let wSc2 := if (BitVec.zeroExtend 64 sc1_16).ult x0 then wSc1 + 1#32 else wSc1
      (idx < 32) &&
      (baseSc + 1 < 48) &&
      (sc1 < 48) &&
      (sizeToClassUnits u < 48) &&
      (idxBv == BitVec.ofNat 32 idx) &&
      (BitVec.zeroExtend 64 idxBv == BitVec.ofNat 64 idx) &&
      ((BitVec.signExtend 64 wMid) <<< 1 == BitVec.ofNat 64 (2 * (baseSc + 1))) &&
      ((BitVec.signExtend 64 wSc1) <<< 1 == BitVec.ofNat 64 (2 * sc1)) &&
      (wSc2 == BitVec.ofNat 32 (sizeToClassUnits u))
    else true

private theorem checkNestedSizeToClassGrid_true : checkNestedSizeToClassGrid = true := by
  decide +kernel

private theorem nested_sizeToClass_bv {u : Nat} (hu10 : 10 ≤ u) (hu127 : u ≤ 127) :
    let x0 : BitVec 64 := BitVec.ofNat 64 (u + 1)
    let w0 : BitVec 32 := x0.setWidth 32
    let w5 : BitVec 32 := 0x076be629#32
    let w2a := (w0 >>> 2) ||| (w0 >>> 1)
    let w2b := w2a ||| (w2a >>> 2)
    let w2c := w2b ||| (w2b >>> 4)
    let w2d := w2c ||| (w2c >>> 8)
    let w2e := w2d ||| (w2d >>> 16)
    let w6 := w2e + 1#32
    let p2 := w6 &&& ~~~w2e
    let idxBv := (p2 * w5) >>> 27
    let idx := sizeToClassHashIdx u
    let b8 := debruijn32Table.getD idx 0#8
    let wBase := (BitVec.zeroExtend 32 b8 - 1#32) <<< 2
    let wMid := wBase + 1#32
    let wHi := wBase + 2#32
    let baseSc := (b8.toNat - 1) * 4
    let scMid16 := BitVec.ofNat 16 (sizeClass (baseSc + 1))
    let wSc1 := if (BitVec.zeroExtend 64 scMid16).ult x0 then wHi else wBase
    let sc1 := if u + 1 > sizeClass (baseSc + 1) then baseSc + 2 else baseSc
    let sc1_16 := BitVec.ofNat 16 (sizeClass sc1)
    let wSc2 := if (BitVec.zeroExtend 64 sc1_16).ult x0 then wSc1 + 1#32 else wSc1
    idx < 32 ∧ baseSc + 1 < 48 ∧ sc1 < 48 ∧ sizeToClassUnits u < 48 ∧
    idxBv = BitVec.ofNat 32 idx ∧
    BitVec.zeroExtend 64 idxBv = BitVec.ofNat 64 idx ∧
    (BitVec.signExtend 64 wMid) <<< 1 = BitVec.ofNat 64 (2 * (baseSc + 1)) ∧
    (BitVec.signExtend 64 wSc1) <<< 1 = BitVec.ofNat 64 (2 * sc1) ∧
    wSc2 = BitVec.ofNat 32 (sizeToClassUnits u) := by
  have h := List.all_eq_true.mp checkNestedSizeToClassGrid_true u (List.mem_range.mpr (by omega))
  simp only [hu10, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem split_debruijn_ro (dbAddr : BitVec 64) {idx : Nat} (hidx : idx < 32) (R : SepProp) :
    ∃ Rest : SepProp, ((dbAddr ↦ᵣ debruijn32Table) ∗ R) =
      (((dbAddr + BitVec.ofNat 64 idx) ↦₈ᵣ debruijn32Table.getD idx 0#8) ∗ Rest ∗ R) := by
  have hlen : idx + 1 ≤ debruijn32Table.length := by rw [debruijn32Table_length]; omega
  refine ⟨(dbAddr ↦ᵣ debruijn32Table.take idx) ∗
    ((dbAddr + BitVec.ofNat 64 (idx + 1)) ↦ᵣ debruijn32Table.drop (idx + 1)), ?_⟩
  rw [pointsToBytesRO_split3 dbAddr debruijn32Table idx 1 hlen,
    pointsToBytesRO_take1_eq_pointsTo8RO _ _ _ hlen]
  simp only [sepConj_assoc]

/-! ## In-Band Marker Zeroing Loop -/

private theorem cinc_hi_eq (a b : BitVec 64) (w : BitVec 32) :
    BitVec.setWidth 32
      (if a.ule b = true then BitVec.setWidth 64 w
       else BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 w + 1#64))) =
    (if b.ult a = true then w + 1#32 else w) := by
  bv_robdd

private theorem lsl32_2 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v <<< 2) = v <<< 2 := by
  bv_bits

private theorem lsr32_2 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 2) = v >>> 2 := by
  bv_bits

private theorem lsr32_27 (v : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 v >>> 27) = v >>> 27 := by
  bv_bits

private theorem zext32_ofNat_lt32 {n : Nat} (h : n < 32) :
    BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  bv_omega

theorem tierCAllocatorVm_group_nested_prepare [RlpTierCHeapPlaced]
    (s : State) (sc cnt' : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hv : ValidNestedCnt sc cnt')
    (hpc : s.pc = tierCGroupNestedPl26.base + 1636#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx26 : s.readReg64 .x26 = Obj.pageOf tierCEnframeStoreAddrs.sizeClasses) :
    let u := cnt' * sizeClass sc
    let pSc := sizeToClassUnits u
    let needed := cnt' * slotStride sc + 12
    SepWP (tierCGroupNestedPC26.rebase tierCGroupNestedPl26.base (fun _ => none)) (tierCGroupNestedPl26.base) s
      ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
       (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg32 .x0 = BitVec.ofNat 32 pSc ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 needed ∧
        sf.readReg32 .x25 = BitVec.ofNat 32 pSc ∧
        sf.readReg64 .lr = tierCGroupNestedPl26.base + 1772#64 ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x25 → r ≠ .x30 → sf.readReg64 r = s.readReg64 r) ∧
        (P_f ⊢ (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
          (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  intro u pSc needed
  have ⟨hmul, hu_lo, hu_hi⟩ := nested_u_bounds hsc hv
  have hx0_u : s.readReg64 .x0 = BitVec.ofNat 64 (16 * (cnt' * sizeClass sc)) := by rw [hx0, hmul]
  have hx25_u :
      BitVec.ofNat 64 (16 * (cnt' * sizeClass sc)) >>> 4 = BitVec.ofNat 64 (cnt' * sizeClass sc) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * (cnt' * sizeClass sc) < 2 ^ 64),
        Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : cnt' * sizeClass sc < 2 ^ 64)]
    omega
  by_cases hu9 : u ≤ 9
  · have hbr : (BitVec.ofNat 64 (16 * (cnt' * sizeClass sc))).ule 144#64 = true := by
      rw [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (cnt' * sizeClass sc) < 2 ^ 64)]
      change 16 * (cnt' * sizeClass sc) ≤ 144; omega
    have hpSc_eq : pSc = cnt' * sizeClass sc := by simp [pSc, sizeToClassUnits, hu9, u]
    wp_steps
    refine SepWP.done (by simp) (by simp [hrun])
      ⟨by simp [hrun], by simp, by simp [State.spAligned], psp_rfl, rfl, rfl, ?_, ?_, ?_,
       by simp, ?_, by sep_entail⟩
    · simp [State.readReg32, hpSc_eq]
    · simp [needed, hmul]; bv_omega
    · simp [State.readReg32, hpSc_eq]
    · intro r hr0 hr1 _ _ _ _ _ hr25 hr30
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ hr30,
        State.readReg64_writeReg64_ne _ _ _ _ hr0,
        State.readReg64_writeReg64_ne _ _ _ _ hr25,
        State.readReg64_writeReg64_ne _ _ _ _ hr1]
  · have hu10 : 10 ≤ cnt' * sizeClass sc := by omega
    have hbr : (BitVec.ofNat 64 (16 * (cnt' * sizeClass sc))).ule 144#64 = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (cnt' * sizeClass sc) < 2 ^ 64)]
      change ¬ (16 * (cnt' * sizeClass sc) ≤ 144); omega
    obtain ⟨hidx_lt, hbaseMid_lt, hsc1_lt, _hpSc_lt, _hidxBv, hidx64, hmidOff, hsc1Off, hwSc2⟩ :=
      nested_sizeToClass_bv hu10 hu_hi
    have hx0_add1 : BitVec.ofNat 64 (cnt' * sizeClass sc) + 1#64 =
        BitVec.ofNat 64 (cnt' * sizeClass sc + 1) :=
      (BitVec.ofNat_add (cnt' * sizeClass sc) 1).symm
    have hneed_add : BitVec.ofNat 64 (16 * (cnt' * sizeClass sc)) + 12#64 =
        BitVec.ofNat 64 needed := by
      simp only [needed, hmul]; exact (BitVec.ofNat_add (16 * (cnt' * sizeClass sc)) 12).symm
    let idx := sizeToClassHashIdx (cnt' * sizeClass sc)
    let b8 := debruijn32Table.getD idx 0#8
    let baseSc := (b8.toNat - 1) * 4
    let sc1 := if cnt' * sizeClass sc + 1 > sizeClass (baseSc + 1) then baseSc + 2 else baseSc
    refine SepWP.join_same (pc_join := tierCGroupNestedPl26.base + 1716#64)
      (fun s1 => s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ PureStatePres s s1 ∧ s1.mem = s.mem ∧ s1.physMemAvail = s.physMemAvail ∧
        s1.readReg64 .x0 = BitVec.ofNat 64 (cnt' * sizeClass sc + 1) ∧
        s1.readReg64 .x1 = BitVec.ofNat 64 needed ∧
        s1.readReg64 .x2 = BitVec.ofNat 64 idx ∧
        s1.readReg64 .x3 = tierCEnframeStoreAddrs.sizeClasses ∧
        s1.readReg64 .x4 = tierCEnframeStoreAddrs.debruijnFree ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
          r ≠ .x25 → s1.readReg64 r = s.readReg64 r)) ?_ ?_
    · wp_steps
      refine SepWP.done (by simp) (by simp [hrun])
        ⟨⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, by sep_entail⟩
      · simp [hx0_add1]
      · simp
      · refine Eq.trans ?_ hidx64
        simp [hx0_add1, lsr32_2, lsr32_27]
      · simp
      · simp
      · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ hr0, State.readReg64_writeReg64_ne _ _ _ _ hr1,
          State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
          State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5,
          State.readReg64_writeReg64_ne _ _ _ _ hr6, State.readReg64_writeReg64_ne _ _ _ _ hr25]
    · intro s1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hphys1, hs1_0, hs1_1, hs1_2, hs1_3, hs1_4, hs1_regs⟩
      have hidx_zext := zext32_ofNat_lt32 hidx_lt
      have hDbAddr : tierCEnframeStoreAddrs.debruijnFree + BitVec.ofNat 64 idx =
          tierCEnframeStoreAddrs.debruijnFree + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) := by
        change _ = tierCEnframeStoreAddrs.debruijnFree + BitVec.zeroExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 idx))
        rw [hidx_zext]
      have hMidAddr : tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * (baseSc + 1)) =
          tierCEnframeStoreAddrs.sizeClasses + BitVec.signExtend 64
            (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.zeroExtend 32 b8 - 1#32) <<< 2) + 1#32) <<< 1 := by
        rw [lsl32_2, hmidOff]
      obtain ⟨RestDb, hSplitDb⟩ := split_debruijn_ro tierCEnframeStoreAddrs.debruijnFree hidx_lt Frame
      obtain ⟨RestScMid, hSplitScMid⟩ := split_sizeClass_ro tierCEnframeStoreAddrs.sizeClasses hbaseMid_lt
        (((tierCEnframeStoreAddrs.debruijnFree + BitVec.ofNat 64 idx) ↦₈ᵣ b8) ∗ RestDb ∗ Frame)
      conv =>
        arg 4
        rw [hSplitDb, hSplitScMid, hDbAddr, hMidAddr]
      refine SepWP.seq (mid := tierCGroupNestedPl26.base + 1752#64)
        (Mid := fun sm Pm =>
          (sm.sp = s.sp ∧ sm.spAligned = s.spAligned ∧ PureStatePres s sm ∧ sm.mem = s.mem ∧ sm.physMemAvail = s.physMemAvail ∧
            sm.readReg64 .x0 = BitVec.ofNat 64 (cnt' * sizeClass sc + 1) ∧
            sm.readReg64 .x1 = BitVec.ofNat 64 needed ∧
            sm.readReg64 .x2 = tierCEnframeStoreAddrs.sizeClasses ∧
            sm.readReg32 .x25 =
              (let wBase := (BitVec.zeroExtend 32 b8 - 1#32) <<< 2
               if (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass (baseSc + 1)))).ult
                    (BitVec.ofNat 64 (cnt' * sizeClass sc + 1))
               then wBase + 2#32 else wBase) ∧
            (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
              r ≠ .x25 → sm.readReg64 r = s.readReg64 r)) ∧
          Pm = ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
            (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ Frame)) ?_ ?_
      ·
        wp_steps
        conv => arg 4; rw [← hMidAddr, ← hDbAddr]
        refine SepWP.done rfl (by simp [hrun1])
          ⟨⟨by simp [hsp1], by simpa [State.spAligned] using hal1, hpsp1, hmem1, hphys1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [hs1_0]
        · simp [hs1_1]
        · simp
        · simp [State.readReg32]; rfl
        · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr2, State.readReg64_writeReg64_ne _ _ _ _ hr3,
            State.readReg64_writeReg64_ne _ _ _ _ hr4, State.readReg64_writeReg64_ne _ _ _ _ hr5,
            State.readReg64_writeReg64_ne _ _ _ _ hr25]
          exact hs1_regs r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
        · simpa only [sepConj_assoc] using (hSplitScMid.symm.trans (by rw [← hSplitDb]))
      · intro sm Pm hpcm hrunm ⟨⟨hspm, halm, hpspm, hmemm, hphysm, hm0, hm1, hm2, hm25, hmregs⟩, hPm⟩
        subst hPm
        have hSc1Addr : tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * sc1) =
            tierCEnframeStoreAddrs.sizeClasses + BitVec.signExtend 64 (BitVec.setWidth 32 (sm.readReg64 .x25)) <<< 1 := by
          change _ = tierCEnframeStoreAddrs.sizeClasses + BitVec.signExtend 64 (sm.readReg32 .x25) <<< 1
          rw [hm25, hsc1Off]
        obtain ⟨RestSc1, hSplitSc1⟩ := split_sizeClass_ro tierCEnframeStoreAddrs.sizeClasses hsc1_lt
          ((tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ Frame)
        conv => arg 4; rw [hSplitSc1, hSc1Addr]
        wp_steps
        conv => arg 4; rw [← hSc1Addr]
        refine SepWP.done (by simp) (by simp [hrunm])
          ⟨by simp [hrunm], hspm, by simpa [State.spAligned] using halm, hpspm, hmemm, hphysm,
           ?_, ?_, ?_, by simp, ?_, ?_⟩
        · change BitVec.setWidth 32
              (if (BitVec.ofNat 64 (cnt' * sizeClass sc + 1)).ule
                    (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc1))) = true
               then BitVec.setWidth 64 (sm.readReg32 .x25)
               else BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (sm.readReg32 .x25) + 1#64))) =
              BitVec.ofNat 32 pSc
          rw [cinc_hi_eq, hm25]; exact hwSc2
        · simp [hm1]
        · change BitVec.setWidth 32
              (if (BitVec.ofNat 64 (cnt' * sizeClass sc + 1)).ule
                    (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc1))) = true
               then BitVec.setWidth 64 (sm.readReg32 .x25)
               else BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (sm.readReg32 .x25) + 1#64))) =
              BitVec.ofNat 32 pSc
          rw [cinc_hi_eq, hm25]; exact hwSc2
        · intro r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25 hr30
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ hr30, State.readReg64_writeReg64_ne _ _ _ _ hr0,
            State.readReg64_writeReg64_ne _ _ _ _ hr25, State.readReg64_writeReg64_ne _ _ _ _ hr2]
          exact hmregs r hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr25
        · have hRew : (((tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * sc1)) ↦₁₆ᵣ
                BitVec.ofNat 16 (sizeClass sc1)) ∗ RestSc1 ∗
              (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ Frame) =
              ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
                (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗ Frame) := by
            simpa only [sepConj_assoc] using hSplitSc1.symm
          rw [hRew]; sep_entail

end CaseStudies.AlloyRlp.Proofs
