module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupNestedZero

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact in-band bytes established by the actual nested enframe path. -/
structure TierCNestedEnframeBytes (pg : GroupDesc) (pIdx off sc cnt : Nat)
    (bs : List (BitVec 8)) : Prop where
  length : bs.length = pg.stride + 1
  start : bs.getD 0 0#8 = 0#8
  end_ : bs.getD pg.stride 0#8 = 0#8
  marker : bs.getD (16 * off) 0#8 = 0#8
  tag : bs.getD (16 * off + 1) 0#8 = BitVec.ofNat 8 ((6 <<< 5) ||| pIdx)
  offset0 : bs.getD (16 * off + 2) 0#8 =
    (unpack16 (BitVec.ofNat 16 (((pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)).toNat - pg.storage.toNat) / 16))).getD 0 0#8
  offset1 : bs.getD (16 * off + 3) 0#8 =
    (unpack16 (BitVec.ofNat 16 (((pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)).toNat - pg.storage.toNat) / 16))).getD 1 0#8
  markers : ∀ j, j ≤ cnt → bs.getD (16 * off + 16 + j * slotStride sc) 0#8 = 0#8

/-- Compose the real offset selection, every header/footer store and the whole
terminating zero loop, from +1936 to common publication +1188. The conditions
are the actual claimed-parent geometry and the prepared recursive request. -/
theorem tierCAllocatorVm_group_nested_enframe [RlpTierCHeapPlaced]
    (s : State) (m : BitVec 64) (pSc pIdx sc cnt : Nat) (pg : GroupDesc)
    (bs : List (BitVec 8)) (F : SepProp)
    (hpIdx31 : pIdx ≤ 31) (hpStrLo : 16 ≤ slotStride pSc)
    (hStrLe : slotStride pSc ≤ pg.stride) (hStrHi : pg.stride ≤ 65524)
    (hpStrDiv : slotStride pSc % 16 = 0) (hStrDiv : pg.stride % 16 = 0)
    (hStorageHi : pg.storage.toNat + (pIdx + 1) * pg.stride ≤ 2 ^ 48 + 4)
    (hcnt2 : 2 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hStrideLo : 16 ≤ slotStride sc) (hStrideHi : slotStride sc ≤ 2032)
    (hNeed : 12 + cnt * slotStride sc ≤ slotStride pSc - 4)
    (hbsLen : bs.length = pg.stride + 1) (hbs0 : bs.getD 0 0#8 = 0#8)
    (hbsEnd : bs.getD pg.stride 0#8 = 0#8)
    (hpc : s.pc = tierCGroupOffPl26.base + 1936#64) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 pIdx)
    (hx3 : s.readReg64 .x3 = BitVec.ofNat 64 (slotStride pSc - 4))
    (hw5 : s.readReg32 .x5 = BitVec.ofNat 32 (slotStride pSc - 4))
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 pg.stride)
    (hx7 : s.readReg64 .x7 = pg.metaPtr)
    (hx19 : s.readReg64 .x19 = m) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (tierCGroupOffPC26.rebase tierCGroupOffPl26.base (fun _ => none))
      (tierCGroupOffPl26.base + 1188#64) s
      ((pg.metaPtr ↦ₛ pg.metaBytes) ∗ ((pg.slotStart pIdx - 4#64) ↦ₛ bs) ∗
        ((m + 32#64) ↦₆₄ 0#64) ∗ F)
      (fun sf Q => sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 (cnt - 1) ∧ sf.readReg64 .x2 = BitVec.ofNat 64 (cnt - 1) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 →
          r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 →
          sf.readReg64 r = s.readReg64 r) ∧
        ∃ off bs', off ≤ (pg.stride - slotStride pSc) / 16 ∧
          sf.readReg64 .x0 = pg.slotStart pIdx + BitVec.ofNat 64 (16 * off) ∧
          TierCNestedEnframeBytes pg pIdx off sc cnt bs' ∧
          (Q ⊢ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ ((pg.slotStart pIdx - 4#64) ↦ₛ bs') ∗
            ((m + 32#64) ↦₆₄ 0#64) ∗ F)) (fun _ => ⌜False⌝) := by
  let OffF := ((m + 32#64) ↦₆₄ 0#64) ∗ F
  refine SepWP.seq (tierCAllocatorVm_group_nested_offset s pSc pIdx pg bs OffF hpIdx31
    hpStrLo hStrLe hStrHi hbsLen hbs0 hpc hrun hx1 hx3 hw5 hx6 hx7) ?_
  rintro sB PB hpcB hrunB ⟨off, hoff, _, hspB, halB, hpB, hmB, hfB,
    h0B, h1B, h2B, h4B, h5B, h6B, h7B, h8B, hrB, hPB⟩
  subst PB
  have h19B := (hrB .x19 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hx19
  have h20B := (hrB .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hx20
  have h24B := (hrB .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hx24
  have hFit : 16 * off + 16 + cnt * slotStride sc ≤ pg.stride := by omega
  have hNoWrap : pg.storage.toNat + pIdx * pg.stride + 16 * off < 2 ^ 64 := by
    have hmul : (pIdx + 1) * pg.stride = pIdx * pg.stride + pg.stride := by rw [Nat.add_mul]; simp
    omega
  refine SepWP.seq (tierCAllocatorVm_group_nested_header sB pSc pIdx off pg bs OffF
    hpStrLo hStrLe hStrHi hoff hbsLen hbs0 hbsEnd hpcB hrunB
    h0B h1B h2B h4B h5B h6B h7B h8B) ?_
  rintro sC PC hpcC hrunC ⟨_, hspC, halC, hpC, hmC, hfC,
    h0C, h1C, h4C, h5C, h6C, h8C, hrC, bs1, hl1, hz1, ho1, he1, hPC⟩
  subst PC
  have h19C := (hrC .x19 (by decide) (by decide) (by decide)).trans h19B
  have h20C := (hrC .x20 (by decide) (by decide) (by decide)).trans h20B
  have h24C := (hrC .x24 (by decide) (by decide) (by decide)).trans h24B
  let RsvF := (pg.metaPtr ↦ₛ pg.metaBytes) ∗ ((m + 32#64) ↦₆₄ 0#64) ∗ F
  refine SepWP.weaken_pre (P' := ((pg.slotStart pIdx - 4#64) ↦ₛ bs1) ∗ RsvF)
    (Entails.of_eq (by dsimp only [OffF, RsvF]; ac_rfl)) ?_
  refine SepWP.seq (tierCAllocatorVm_group_nested_reserve sC pSc pIdx off pg bs1 RsvF
    hpIdx31 hpStrLo hpStrDiv hStrHi hStrDiv hoff hStrLe hNoWrap hl1 hz1 ho1 he1
    hpcC hrunC h0C h1C h4C h5C h6C h8C) ?_
  rintro sD PD hpcD hrunD ⟨_, hspD, halD, hpD, hmD, hfD,
    h0D, h1D, h6D, hrD, bs2, hl2, hz2, ho2, _, hu0, hu1, he2, hPD⟩
  subst PD
  have h19D := (hrD .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19C
  have h20D := (hrD .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20C
  have h24D := (hrD .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24C
  let FinF := (pg.metaPtr ↦ₛ pg.metaBytes) ∗ F
  refine SepWP.weaken_pre (P' := ((m + 32#64) ↦₆₄ 0#64) ∗
    ((pg.slotStart pIdx - 4#64) ↦ₛ bs2) ∗ FinF)
    (Entails.of_eq (by dsimp only [FinF, RsvF]; ac_rfl)) ?_
  refine SepWP.seq (tierCAllocatorVm_group_nested_finish sD pIdx off cnt m pg bs2 FinF
    hpIdx31 hcnt32 (by omega) hpcD hrunD h0D h1D h6D h19D h20D) ?_
  rintro sE PE hpcE hrunE ⟨_, hspE, halE, hpE, hmE, hfE,
    h0E, h1E, h2E, h3E, hrE, hl3, htag3, hout3, hPE⟩
  subst PE
  let bs3 := replaceSlice bs2 (16 * off + 1) [BitVec.ofNat 8 ((6 <<< 5) ||| pIdx)]
  have h20E := (hrE .x20 (by decide) (by decide) (by decide) (by decide)).trans h20D
  have h24E := (hrE .x24 (by decide) (by decide) (by decide) (by decide)).trans h24D
  refine SepWP.weaken_pre (P' := ((pg.slotStart pIdx - 4#64) ↦ₛ bs3) ∗ RsvF)
    (Entails.of_eq (by dsimp only [FinF, RsvF, bs3]; ac_rfl)) ?_
  have hbase : (pg.slotStart pIdx - 4#64) + BitVec.ofNat 64 (16 * off + 16) =
      (pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)) + 12#64 := by bv_omega
  refine SepWP.mono (tierCAllocatorVm_group_nested_zero (cnt + 1) 0 cnt (slotStride sc)
    (16 * off + 16) sE (pg.slotStart pIdx - 4#64)
    (pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)) bs3 RsvF
    (by omega) (by omega) hcnt2 hcnt32 hStrideLo hStrideHi hbase
    (by dsimp only [bs3]; rw [hl3, hl2]; omega)
    (by dsimp only [bs3]; rw [hl3, hl2]; omega) hpcE hrunE
    (by simpa using h1E) h2E h3E h20E h24E) ?_
  rintro sf Q _ _ ⟨hs, hspF, halF, hpF, hmF, hfF, h1F, h2F, hrF,
    bsf, hlf, hzf, houtf, hQ⟩
  refine ⟨hs, hspF.trans (hspE.trans (hspD.trans (hspC.trans hspB))),
    halF.trans (halE.trans (halD.trans (halC.trans halB))),
    hpB.trans (hpC.trans (hpD.trans (hpE.trans hpF))),
    hmF.trans (hmE.trans (hmD.trans (hmC.trans (congrArg Memory.perm hmB)))),
    hfF.trans (hfE.trans (hfD.trans (hfC.trans hfB))), h1F, h2F, ?_, off, bsf, hoff,
    (hrF .x0 (by decide) (by decide)).trans h0E, ?_, ?_⟩
  · intro r r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    exact (hrF r r1 r2).trans ((hrE r r1 r2 r3 r4).trans
      ((hrD r r1 r3 r4 r5 r6).trans ((hrC r r0 r3 r4).trans
        (hrB r r0 r2 r3 r4 r6 r8 r9 r10 r11))))
  · have hsmall : ∀ idx, idx < 16 * off + 4 → bsf.getD idx 0#8 = bs3.getD idx 0#8 := by
      intro idx hidx
      exact houtf idx (fun _ _ _ => by omega)
    refine ⟨hlf.trans (hl3.trans hl2), ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => hzf j (by omega) hj⟩
    · rw [hsmall 0 (by omega), hout3 0 (by omega), hz2]
    · by_cases hh : ∃ j, j ≤ cnt ∧ pg.stride = 16 * off + 16 + j * slotStride sc
      · obtain ⟨j, hj, he⟩ := hh
        rw [he]; exact hzf j (by omega) hj
      · rw [houtf _ (fun j _ hj he => hh ⟨j, hj, he⟩), hout3 _ (by omega), he2]
    · rw [hsmall _ (by omega), hout3 _ (by omega), ho2]
    · rw [hsmall _ (by omega)]; exact htag3
    · rw [hsmall _ (by omega), hout3 _ (by omega)]; exact hu0
    · rw [hsmall _ (by omega), hout3 _ (by omega)]; exact hu1
  · exact Entails.trans hQ (Entails.of_eq (by dsimp only [RsvF]; ac_rfl))

end CaseStudies.AlloyRlp.Proofs
