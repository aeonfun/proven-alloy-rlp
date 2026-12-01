module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedBounds
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedModel
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual nested recursive-return continuation through all enframe stores,
marker iterations, publication and restoring RET. The original full parent
core supplies the claimed slot and is resealed around the constructed child.
This lemma assumes no callee correctness or allocation-success contract. -/
theorem raw_slot_nested_return [RlpRawPlaced]
    (sc cnt' inflight : Nat) (hsc : sc < 48) (hv : ValidNestedCnt sc cnt')
    (γ : GhostName) (tp brkStart m : BitVec 64) (tail : List (BitVec 64))
    (liveCost peakCost : Nat) (st2 : MallocngSt) (s0 s_ret : State)
    (pSc pIdx : Nat) (pg : GroupDesc) (F : SepProp)
    (hpSc24 : pSc ≤ 24) (hscLtP : sc < pSc)
    (hNeedNom : cnt' * slotStride sc + 12 ≤ nominalSlotCap pSc)
    (hpSc : pg.sc = pSc) (hpg : pg ∈ st2.groups)
    (hpIdx : pIdx < pg.slots.length) (hClaimed : pg.slots[pIdx]'hpIdx = .claimed)
    (hpScA : pSc < st2.ctx.active.length)
    (hPgMetaEq : pg.metaPtr = st2.ctx.active[pSc]'hpScA)
    (hAct0 : ∀ h : sc < st2.ctx.active.length, st2.ctx.active[sc]'h = 0#64)
    (hRes : st2.reservedMetas = m :: tail)
    (hpc_r : s_ret.pc = rawPl26.base + allocSlotOff_after_self)
    (hrun_r : s_ret.status = .Running)
    (hsp_r0 : s_ret.sp = s0.sp - 96#64) (hal_r : s_ret.spAligned = true)
    (hvr : calleeSavedVRegs s_ret = calleeSavedVRegs s0)
    (hw0_r : s_ret.readReg32 .x0 = BitVec.ofNat 32 pIdx)
    (hw25_r : s_ret.readReg32 .x25 = BitVec.ofNat 32 pSc)
    (h19r : s_ret.readReg64 .x19 = m) (h20r : s_ret.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (h21r : s_ret.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h22r : s_ret.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (h23r : s_ret.readReg64 .x23 = BitVec.ofNat 64 sc)
    (h24r : s_ret.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (h26r : s_ret.readReg64 .x26 = pageOf (rawAllocatorAddrs rawMpl).sizeClasses)
    (h28r : s_ret.readReg64 .x28 = BitVec.ofNat 64 cnt')
    (hcl_r : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s_ret.mem) :
    let Saved := AllocSlotSaved12 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
      (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x21) (s0.readReg64 .x22)
      (s0.readReg64 .x23) (s0.readReg64 .x24) (s0.readReg64 .x25) (s0.readReg64 .x26)
      (s0.readReg64 .x27) (s0.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s_ret
      (Saved ∗ F ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ (m ↦ₛ List.replicate 40 0#8) ∗
        MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
          brkStart s_ret.brk liveCost peakCost st2 ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        RawSlotPureStatePres s_ret sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x0 = 0#64)
        (fun sf => ∃∗ next : MallocngSt,
          ⌜(∃ off actB slotBs hscU, off ≤ (pg.stride - slotStride pSc) / 16 ∧
            (actB &&& 0x1f#8).toNat = cnt' - 1 ∧ slotBs.length = pg.stride + 1 ∧
            next = rawSlotNestedState st2 m (pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
              sc (cnt' - 1) actB pg pIdx slotBs tail hscU) ∧
            totalLiveEffCost next = totalLiveEffCost st2 ∧ totalLiveCount next = totalLiveCount st2 ∧
            dynamicRootRegions next = dynamicRootRegions st2⌝ ∗
          MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
            brkStart sf.brk liveCost peakCost next ∗ Saved ∗ F ∗
          MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp))
      (fun _ => ⌜False⌝) := by
  intro Saved
  have hcnt2 : 2 ≤ cnt' := hv.1
  have hcnt32 : cnt' ≤ 32 := hv.2.1
  have ⟨hStrScLo, _⟩ := slotStride_bounds_48 hsc
  have hStrSc2032 : slotStride sc ≤ 2032 := by
    have := Nat.mul_le_mul_right (slotStride sc) hcnt2
    have := hv.2.2.1
    omega
  let RoRest := ((rawAllocatorAddrs rawMpl).medCntTab ↦ᵣ medCntTabBytes) ∗
    ((rawAllocatorAddrs rawMpl).smallCntTab ↦ᵣ smallCntTabBytes) ∗
    ((rawAllocatorAddrs rawMpl).debruijnAlloc ↦ᵣ debruijn32Table)
  have hRoSplit : MallocngRoTablesA (rawAllocatorAddrs rawMpl) =
      (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
       ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ RoRest) := by
    unfold MallocngRoTablesA MallocngRoTablesAt
    dsimp only [RoRest]
  conv => arg 4; unfold MallocngCoreStInflightA MallocngRuntime; simp only [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro errnoVal
  conv => arg 4; simp only [show ∀ (P : SepProp) (φ : Prop) (Q : SepProp), P ∗ (⌜φ⌝ ∗ Q) = ⌜φ⌝ ∗ (P ∗ Q) from
    fun P _ _ => by rw [← sepConj_assoc, sepConj_comm P, sepConj_assoc]]
  apply SepWP.pure_elim; intro hwf2
  obtain ⟨hActL2, hUseL2, hUnmL2, hBncL2, _, hLstL2⟩ := hwf2.ctx_lens
  obtain ⟨CtxRest, hCtxSp, hCtxFd⟩ := ctx_split_fields (rawAllocatorAddrs rawMpl).ctx st2.ctx hActL2 hUseL2 hUnmL2 hBncL2
  obtain ⟨hpIdx31, hpLast31, hMap52, hpgNested, hMapHi, hpStrLo, hpStrDiv, hStrLe, hStrHi, hStrDiv,
    hEndStor, hpStNat, hpEnNat, hpSbNat, hpStorNat, hMemHi, hSbEnd, hbsLen, hbs0, hbsEnd, PgRest, hBmSplit, hPgResid⟩ :=
    claimed_parent_extract hwf2 hpg hpIdx hClaimed hpSc hpSc24
  let slotBase := pg.slotStart pIdx - 4#64; let bs := readBytesFromMap st2.byteVal slotBase (pg.stride + 1)
  obtain ⟨ActPRest, hActPSp, hActPUp⟩ := words64_focus_set ((rawAllocatorAddrs rawMpl).ctx + 80#64) st2.ctx.active pSc hpScA
  let RestCore := MallocngLiveAuth γ st2.liveMap ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗
    ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗ (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st2.auxvPtr) ∗ MallocngAuxvState γ st2.auxvPtr st2.auxvSnap ∗
    ProtNoneByteMap st2.masterDom (OwnedProtNoneByte st2) st2.byteVal ∗ MappedSet st2.masterDom (OwnedMappedByte st2) ∗
    ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (((rawAllocatorAddrs rawMpl).libc + 3#64) ↦₈ 0#8) ∗ (((rawAllocatorAddrs rawMpl).libc + 48#64) ↦₆₄ 4096#64)
  let MHead := (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ 0#64) ∗ ((m + 24#64) ↦₃₂ 0#32) ∗ ((m + 28#64) ↦₃₂ 0#32)
  let CtxTail := (((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* st2.ctx.usageByClass) ∗ (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ st2.ctx.unmapSeq) ∗
    (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ st2.ctx.bounces) ∗ (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ st2.ctx.seq) ∗ CtxRest
  let InvTail := Saved ∗ F ∗ MHead ∗ CtxTail ∗ RestCore
  let PostLoadTail := (((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ st2.ctx.mmapCounter) ∗ (((rawAllocatorAddrs rawMpl).ctx + 80#64) ↦₆₄* st2.ctx.active) ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ InvTail
  let Resid := ByteMap st2.masterDom (fun a => OwnedRwByte st2 a ∧ ¬ InRegion slotBase (pg.stride + 1) a) st2.byteVal
  let LoadF := ActPRest ∗ (((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗ RoRest) ∗ (slotBase ↦ₛ bs) ∗ PgRest ∗ ((m + 32#64) ↦₆₄ 0#64) ∗ InvTail
  have hActPFold : ((((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * pSc)) ↦₆₄ pg.metaPtr) ∗ ActPRest) = (((rawAllocatorAddrs rawMpl).ctx + 80#64) ↦₆₄* st2.ctx.active) := by
    rw [hActPUp pg.metaPtr, hPgMetaEq, List.set_getElem_self]
  refine SepWP.weaken_pre (P' := (((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ st2.ctx.mmapCounter) ∗ (((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * pSc)) ↦₆₄ pg.metaPtr) ∗
      ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ (pg.metaPtr ↦ₛ pg.metaBytes) ∗ LoadF)
    (Entails.of_eq (by
      dsimp only [LoadF, InvTail, CtxTail, MHead, RestCore, Saved, bs, slotBase]
      rw [hRoSplit, hCtxSp, hActPSp, ← hPgMetaEq, hBmSplit, split_rep40_zero m]; ac_rfl)) ?_
  refine raw_slot_seq_loaded hcl_r (raw_slot_nested_enframe_load s_ret st2.ctx.mmapCounter pSc pIdx pg LoadF
      hpSc24 hpIdx31 hpSc hpLast31 hMap52 hpgNested hMapHi hpc_r hrun_r hw0_r hw25_r h22r h26r) ?_
  rintro sA PA hpcA hrunA ⟨_, hspA, halA, hpspA, hx1A, _, hx3A, hw5A, hx6A, hx7A, hrA, hPA⟩ hclA; rw [hPA]
  have h19A := (hrA .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19r; have h20A := (hrA .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20r; have h21A := (hrA .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21r; have h22A := (hrA .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22r
  have h23A := (hrA .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23r; have h24A := (hrA .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24r; have h28A := (hrA .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28r
  let OffF := PgRest ∗ ((m + 32#64) ↦₆₄ 0#64) ∗ PostLoadTail
  refine SepWP.weaken_pre (P' := (pg.metaPtr ↦ₛ pg.metaBytes) ∗ (slotBase ↦ₛ bs) ∗ OffF)
    (Entails.of_eq (by dsimp only [LoadF, OffF, PostLoadTail]; rw [← hActPFold, hRoSplit]; ac_rfl)) ?_
  refine raw_slot_seq_loaded hclA (raw_slot_nested_enframe_off sA pSc pIdx pg bs OffF hpIdx31 hpStrLo hStrLe hStrHi hbsLen hbs0 hpcA hrunA hx1A hx3A hw5A hx6A hx7A) ?_
  rintro sB PB hpcB hrunB ⟨off, hoffLe, _, hspB, halB, hpspB, hx0B, hx1B, hx2B, hx4B, hw5B, hx6B, hx7B, hx8B, hrB, hPB⟩ hclB; rw [hPB]
  obtain ⟨hNoWrap, hFit, hSbMb16, hSbMb4, hMbLo, hMbAl, hMbEnd, hOffUnits, hCapLe⟩ :=
    enframe_geom_bounds pg pSc pIdx off sc cnt' hpStNat hpEnNat hpSbNat hpStorNat hMemHi hpStrLo hStrLe hStrHi hEndStor hoffLe hNeedNom
  let mb := pg.slotStart pIdx + BitVec.ofNat 64 (16 * off)
  have h19B := (hrB .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19A; have h20B := (hrB .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20A; have h21B := (hrB .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21A; have h22B := (hrB .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22A
  have h23B := (hrB .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23A; have h24B := (hrB .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24A; have h28B := (hrB .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28A
  refine raw_slot_seq_loaded hclB (raw_slot_nested_offset_stores sB pSc pIdx off pg bs OffF hpStrLo hStrLe hStrHi hoffLe hbsLen hbs0 hbsEnd hpcB hrunB hx0B hx1B hx2B hx4B hw5B hx6B hx7B hx8B hclB) ?_
  rintro sC PC hpcC hrunC ⟨_, hspC, halC, hpspC, hx0C, hx1C, hx4C, hw5C, hx6C, hx8C, hrC, bs1, hbs1L, hbs1_0, hbs1_off, hbs1_end, hPC⟩ hclC; rw [hPC]
  have h19C := (hrC .x19 (by decide) (by decide) (by decide)).trans h19B; have h20C := (hrC .x20 (by decide) (by decide) (by decide)).trans h20B; have h21C := (hrC .x21 (by decide) (by decide) (by decide)).trans h21B; have h22C := (hrC .x22 (by decide) (by decide) (by decide)).trans h22B
  have h23C := (hrC .x23 (by decide) (by decide) (by decide)).trans h23B; have h24C := (hrC .x24 (by decide) (by decide) (by decide)).trans h24B; have h28C := (hrC .x28 (by decide) (by decide) (by decide)).trans h28B
  let RsvF := ((m + 32#64) ↦₆₄ 0#64) ∗ Resid ∗ PostLoadTail
  refine SepWP.weaken_pre (P' := (slotBase ↦ₛ bs1) ∗ RsvF) (Entails.of_eq (by dsimp only [OffF, RsvF, Resid, slotBase]; rw [← hPgResid]; ac_rfl)) ?_
  refine raw_slot_seq_loaded hclC (raw_slot_nested_reserve_stores sC pSc pIdx off pg bs1 RsvF hpIdx31 hpStrLo hpStrDiv hStrHi hStrDiv hoffLe hStrLe hNoWrap hbs1L hbs1_0 hbs1_off hbs1_end hpcC hrunC hx0C hx1C hx4C hw5C hx6C hx8C hclC) ?_
  rintro sD PD hpcD hrunD ⟨_, hspD, halD, hpspD, hx0D, hw1D, hw6D, hrD, bs2, hbs2L, hbs2_0, hbs2_off, _, hbs2_2, hbs2_3, hbs2_end, hPD⟩ hclD; rw [hPD]
  have h19D := (hrD .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19C; have h20D := (hrD .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20C; have h21D := (hrD .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21C; have h22D := (hrD .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22C
  have h23D := (hrD .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23C; have h24D := (hrD .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24C; have h28D := (hrD .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28C
  let FinF := Resid ∗ PostLoadTail
  refine SepWP.weaken_pre (P' := ((m + 32#64) ↦₆₄ 0#64) ∗ (slotBase ↦ₛ bs2) ∗ FinF) (Entails.of_eq (by dsimp only [RsvF, FinF]; ac_rfl)) ?_
  refine raw_slot_seq_loaded hclD (raw_slot_nested_tag_stores sD pIdx off cnt' m pg bs2 FinF hpIdx31 hcnt32 (by rw [hbs2L]; omega) hpcD hrunD hx0D hw1D hw6D h19D h20D hclD) ?_
  rintro sE PE hpcE hrunE ⟨_, hspE, halE, hpspE, hx0E, hx1E, hw2E, hw3E, hrE, hbs3L, hbs3_1, hbs3_out, hPE⟩ hclE; rw [hPE]
  let bTag := BitVec.ofNat 8 ((6 <<< 5) ||| pIdx); let bs3 := replaceSlice bs2 (16 * off + 1) [bTag]
  have h19E := (hrE .x19 (by decide) (by decide) (by decide) (by decide)).trans h19D; have h20E := (hrE .x20 (by decide) (by decide) (by decide) (by decide)).trans h20D; have h21E := (hrE .x21 (by decide) (by decide) (by decide) (by decide)).trans h21D; have h22E := (hrE .x22 (by decide) (by decide) (by decide) (by decide)).trans h22D
  have h23E := (hrE .x23 (by decide) (by decide) (by decide) (by decide)).trans h23D; have h24E := (hrE .x24 (by decide) (by decide) (by decide) (by decide)).trans h24D; have h28E := (hrE .x28 (by decide) (by decide) (by decide) (by decide)).trans h28D
  refine SepWP.weaken_pre (P' := (slotBase ↦ₛ bs3) ∗ RsvF) (Entails.of_eq (by dsimp only [FinF, RsvF, slotBase, bs3, bTag]; ac_rfl)) ?_
  refine SepWP.seq (raw_slot_nested_zero_loop (cnt' + 1) 0 cnt' (slotStride sc) (16 * off + 16) sE slotBase mb bs3 RsvF
      (by omega) (by omega) hcnt2 hcnt32 hStrScLo hStrSc2032 hSbMb16 (by rw [hbs3L, hbs2L]; omega) (by rw [hbs3L, hbs2L]; omega)
      hpcE hrunE (by simpa using hx1E) hw2E hw3E h20E h24E hclE) ?_
  rintro spub Ppub hpcpub hrpub ⟨_, hspF, halF, hpspF, hclpub, hx1_p, hx2_p, hrF, bs', hbs'L, hbs'Z, hbs'Out, hPpub⟩
  refine SepWP.weaken_pre hPpub ?_
  have hsp_pub : spub.sp = s0.sp - 96#64 := hspF.trans (hspE.trans (hspD.trans (hspC.trans (hspB.trans (hspA.trans hsp_r0)))))
  have hal_pub : spub.spAligned = true := halF.trans (halE.trans (halD.trans (halC.trans (halB.trans (halA.trans hal_r)))))
  have hpsp_pub : RawSlotPureStatePres s_ret spub := hpspA.trans (hpspB.trans (hpspC.trans (hpspD.trans (hpspE.trans hpspF))))
  have hx0_p : spub.readReg64 .x0 = mb := (hrF .x0 (by decide) (by decide)).trans hx0E
  have h19_p := (hrF .x19 (by decide) (by decide)).trans h19E; have h21_p := (hrF .x21 (by decide) (by decide)).trans h21E; have h22_p := (hrF .x22 (by decide) (by decide)).trans h22E
  have h23_p := (hrF .x23 (by decide) (by decide)).trans h23E; have h28_p := (hrF .x28 (by decide) (by decide)).trans h28E
  let lastIdx := cnt' - 1; have hscA2 : sc < st2.ctx.active.length := (by omega); have hscU2 : sc < st2.ctx.usageByClass.length := (by omega); have hscL2 : sc < st2.activeLists.length := by omega
  have hAct2_sc0 : st2.ctx.active[sc]'hscA2 = 0#64 := hAct0 hscA2; have hbs'LenEq : bs'.length = pg.stride + 1 := hbs'L.trans (hbs3L.trans hbs2L)
  obtain ⟨ActRest, hActSp, hActUp⟩ := words64_focus_set ((rawAllocatorAddrs rawMpl).ctx + 80#64) st2.ctx.active sc hscA2; obtain ⟨UseRest, hUseSp, hUseUp⟩ := words64_focus_set ((rawAllocatorAddrs rawMpl).ctx + 464#64) st2.ctx.usageByClass sc hscU2
  have hHdrFit : (16 * off + 4) + 9 ≤ bs'.length := (by rw [hbs'LenEq]; omega); obtain ⟨mb0, b8Old, hSlotHdrSp⟩ := split_slot_hdr9 slotBase bs' hHdrFit; rw [hSbMb4] at hSlotHdrSp
  let PubF := (((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ st2.ctx.mmapCounter) ∗ ActRest ∗ UseRest ∗ (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ st2.ctx.unmapSeq) ∗ (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ st2.ctx.bounces) ∗
    (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ st2.ctx.seq) ∗ CtxRest ∗ (slotBase ↦ₛ bs'.take (16 * off + 4)) ∗ ((slotBase + BitVec.ofNat 64 (16 * off + 4 + 9)) ↦ₛ bs'.drop (16 * off + 4 + 9)) ∗
    Resid ∗ F ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ RestCore
  refine SepWP.weaken_pre (P' := (((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗ (((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ (st2.ctx.usageByClass[sc]'hscU2)) ∗
      (m ↦₆₄ 0#64) ∗ ((m + 8#64) ↦₆₄ 0#64) ∗ ((m + 16#64) ↦₆₄ 0#64) ∗ ((m + 24#64) ↦₃₂ 0#32) ∗ ((m + 28#64) ↦₃₂ 0#32) ∗ ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 0 <<< 12)) ∗
      (mb ↦₆₄ mb0) ∗ ((mb + 8#64) ↦₈ b8Old) ∗
      ((s0.sp - 96#64) ↦₆₄ s0.readReg64 .x29) ∗ ((s0.sp - 88#64) ↦₆₄ s0.readReg64 .x30) ∗ ((s0.sp - 80#64) ↦₆₄ s0.readReg64 .x19) ∗ ((s0.sp - 72#64) ↦₆₄ s0.readReg64 .x20) ∗
      ((s0.sp - 64#64) ↦₆₄ s0.readReg64 .x21) ∗ ((s0.sp - 56#64) ↦₆₄ s0.readReg64 .x22) ∗ ((s0.sp - 48#64) ↦₆₄ s0.readReg64 .x23) ∗ ((s0.sp - 40#64) ↦₆₄ s0.readReg64 .x24) ∗
      ((s0.sp - 32#64) ↦₆₄ s0.readReg64 .x25) ∗ ((s0.sp - 24#64) ↦₆₄ s0.readReg64 .x26) ∗ ((s0.sp - 16#64) ↦₆₄ s0.readReg64 .x27) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 .x28) ∗ PubF)
    (Entails.of_eq (by have hz0 : (BitVec.ofNat 64 0 <<< 12) = 0#64 := (by decide); rw [hz0]; dsimp only [RsvF, PostLoadTail, InvTail, CtxTail, MHead, Saved, AllocSlotSaved12, PubF, mb]; rw [hActSp, hAct2_sc0, hUseSp, hSlotHdrSp]; ac_rfl)) ?_
  refine SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hclpub (raw_slot_publish_new_group s0.sp (s0.readReg64 .x30) m mb (st2.ctx.usageByClass[sc]'hscU2) 0#64 mb0 0#32 0#32 b8Old
      (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24) (s0.readReg64 .x25) (s0.readReg64 .x26) (s0.readReg64 .x27) (s0.readReg64 .x28) (s0.readReg64 .x29)
      sc lastIdx lastIdx 0 (some pg.metaPtr) (slotStride pg.sc - 4) false PubF _ hsc (by omega) (Nat.le_refl _) hpcpub hrpub hsp_pub hal_pub h22_p h23_p h21_p h19_p hx0_p hx1_p hx2_p
      (by dsimp only [lastIdx]; rw [Nat.sub_add_cancel (by omega)]; exact h28_p) hclpub) ?_
  rintro sf P_f _ _ hclf ⟨_, hsp_f, _, hpsp_f, hperm_f, hx0_f, h19f, h20f, h21f, h22f, h23f, h24f, h25f, h26f, h27f, h28f, h29f, _, actB, hActB, hPf⟩
  have hbrk_f : sf.brk = s_ret.brk := hpsp_f.1.2.1.trans hpsp_pub.1.2.1; have hwf2' : MallocngWFInflight (inflight + 1) (rawAllocatorAddrs rawMpl).base brkStart sf.brk liveCost peakCost st2 := hbrk_f.symm ▸ hwf2
  let slotBs' := replaceSlice bs' (16 * off + 4) (unpack64 m ++ [actB])
  obtain ⟨hSlotL, hVStart, hVEnd, hVMb4, hVMb3, hVMb2, hVMb0, hVMb8, hVCgEnd, hVCgHdr⟩ :=
    enframe_slot_bytes_wf st2.byteVal pg pIdx off sc cnt' m actB bs2 bs3 bs' hcnt2 hFit hStrHi hSbEnd hSbMb4 hbs2L hbs2_0 hbs2_off hbs2_2 hbs2_3 hbs2_end hbs3L hbs3_1 hbs3_out hbs'L hbs'Z hbs'Out
  obtain ⟨hwf', hCost', hCount', hNotMmap, hBmRw, hBmPn, hMpEq⟩ := raw_slot_nested_model hwf2' hsc hscA2 hscL2 hscU2 hAct2_sc0 hRes hpg hpIdx hClaimed
    (hpSc ▸ hpSc24) (hpSc ▸ hscLtP) (by omega : 1 ≤ lastIdx) (by omega : lastIdx ≤ 31) (by rw [hActB]; exact Nat.le_refl _) (by rw [hActB]; omega) hMbLo hMbAl (hpSc ▸ hMbEnd) hOffUnits
    (by dsimp only [lastIdx]; rw [Nat.sub_add_cancel (by omega), hpSc]; exact hCapLe) hSlotL hVStart hVEnd hVMb4 hVMb3 hVMb2 hVMb0 hVMb8 hVCgEnd hVCgHdr
  let initAvail : BitVec 32 := (2#32 <<< BitVec.ofNat 32 ((actB &&& 0x1f#8).toNat)) - 1#32
  let cg : GroupDesc := { metaPtr := m, prev := m, next := m, mem := mb, availMask := initAvail - 1#32, freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~initAvail, lastIdx := lastIdx, sc := sc, maplen := 0, activeByte := actB, parentMeta := some pg.metaPtr, nestedCap := slotStride pg.sc - 4, slots := newGroupSlots lastIdx ((actB &&& 0x1f#8).toNat), freshZero := false }
  let f : GroupDesc → GroupDesc := fun g => if g.metaPtr == pg.metaPtr then { pg with slots := pg.slots.set pIdx (.liveNested m) } else g
  let ctx' : CtxFields := { st2.ctx with active := st2.ctx.active.set sc m, usageByClass := st2.ctx.usageByClass.set sc (st2.ctx.usageByClass[sc]'hscU2 + BitVec.ofNat 64 cg.cnt) }
  let st' : MallocngSt := { st2 with ctx := ctx', reservedMetas := tail, groups := cg :: st2.groups.map f, activeLists := st2.activeLists.set sc [m], masterDom := extendDom st2.masterDom m 40, byteVal := writeBytesToMap (writeBytesToMap st2.byteVal slotBase slotBs') m cg.metaBytes }
  have hnext : st' = rawSlotNestedState st2 m mb sc lastIdx actB pg pIdx slotBs' tail hscU2 := rfl
  change MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart sf.brk liveCost peakCost st' at hwf'
  change totalLiveEffCost st' = totalLiveEffCost st2 at hCost'
  change totalLiveCount st' = totalLiveCount st2 at hCount'
  change ((m ↦ₛ cg.metaBytes) ∗ (slotBase ↦ₛ slotBs') ∗ Resid) =
    ByteMap st'.masterDom (OwnedRwByte st') st'.byteVal at hBmRw
  change ProtNoneByteMap st2.masterDom (OwnedProtNoneByte st2) st2.byteVal =
    ProtNoneByteMap st'.masterDom (OwnedProtNoneByte st') st'.byteVal at hBmPn
  change MappedSet st2.masterDom (OwnedMappedByte st2) =
    MappedSet st'.masterDom (OwnedMappedByte st') at hMpEq
  have hpsp : RawSlotPureStatePres s_ret sf := hpsp_pub.trans hpsp_f
  refine ⟨⟨hsp_f, calleeSaved_of_epilogue h19f h20f h21f h22f h23f h24f h25f h26f h27f h28f h29f
    (hpsp.1.2.2.trans hvr), hpsp, hclf, hx0_f⟩, ?_⟩
  refine Entails.trans ?_ (Entails.sepExists_intro st')
  apply Entails.pure_right
    ⟨⟨off, actB, slotBs', hscU2, hoffLe, hActB, hSlotL, hnext⟩, hCost', hCount',
      hnext ▸ raw_slot_nested_roots hwf2.groups_nodup.1 hpg⟩
  have hcg_meta : cg = { metaPtr := m, prev := m, next := m, mem := mb, availMask := ((2#32 <<< BitVec.ofNat 32 lastIdx) - 1#32) - 1#32, freedMask := (2#32 <<< BitVec.ofNat 32 lastIdx) + ~~~((2#32 <<< BitVec.ofNat 32 lastIdx) - 1#32), lastIdx := lastIdx, sc := sc, maplen := 0, activeByte := actB, parentMeta := some pg.metaPtr, nestedCap := slotStride pg.sc - 4, slots := newGroupSlots lastIdx lastIdx, freshZero := false } := by
    dsimp +zeta only [cg, initAvail]; rw [hActB]
  dsimp only at hPf; rw [← hcg_meta] at hPf; subst hPf
  have hCtxEq : ((((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ st2.ctx.mmapCounter) ∗ ((((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ m) ∗ ActRest) ∗
      ((((rawAllocatorAddrs rawMpl).ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ (st2.ctx.usageByClass[sc]'hscU2 + BitVec.ofNat 64 (lastIdx + 1))) ∗ UseRest) ∗
      ((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ st2.ctx.unmapSeq ∗ ((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ st2.ctx.bounces ∗ ((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ st2.ctx.seq ∗ CtxRest) = ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctx'.toBytes) := by
    rw [hActUp, hUseUp]; exact hCtxFd _ _ _ _ _ _ (by simp [hActL2]) (by simp [hUseL2]) hUnmL2 hBncL2
  have hHdrEq : ((mb ↦₆₄ m) ∗ ((mb + 8#64) ↦₈ actB) ∗ (slotBase ↦ₛ bs'.take (16 * off + 4)) ∗ ((slotBase + BitVec.ofNat 64 (16 * off + 4 + 9)) ↦ₛ bs'.drop (16 * off + 4 + 9))) = (slotBase ↦ₛ slotBs') := by
    have h := fold_slot_hdr9 slotBase bs' hHdrFit m actB; rwa [hSbMb4] at h
  rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf']
  unfold rawMallocSeqCoreRest rawMetaCoreRest MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right errnoVal
  apply Entails.of_eq
  dsimp only [Saved, AllocSlotSaved12, PubF, RestCore, Resid, slotBase, slotBs', mb, st', ctx', cg, initAvail, lastIdx] at hCtxEq hHdrEq hBmRw hBmPn hMpEq ⊢
  rw [← hCtxEq, ← hBmRw, ← hHdrEq, ← hBmPn, ← hMpEq]
  ac_rfl

end CaseStudies.AlloyRlp.Proofs.Raw
