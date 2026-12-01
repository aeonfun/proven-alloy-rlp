module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotEntry
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_slot_debruijn_addr [RlpRawPlaced] :
    rawPl26.ρ "debruijn32.4681 [musl_heap]" = (rawAllocatorAddrs rawMpl).debruijnFree := raw_malloc_debruijn_addr

/-! Actual alloc_slot bit-pop, full inflight-core reseal and restoring RET.
No stack, mapping, context, authoritative live map or caller frame is lost.
The unchanged physical budget is retained in RawSlotPureStatePres. -/

theorem raw_slot_fast_pop_ret [RlpRawPlaced]
    {inflight sc req : Nat} (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    {γ : GhostName} {sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAvNe : g.availMask ≠ 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_fast_pop) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hw0 : s.readReg32 .x0 = g.availMask)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) ret_pc s
      (SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ idx : Nat,
          sf.status = .Running ∧ sf.sp = sp0 ∧ sf.spAligned = true ∧
          RawSlotPureStatePres s sf ∧
          st1.reservedMetas = st.reservedMetas ∧
          st1.liveMap = st.liveMap ∧
          totalLiveEffCost st1 = totalLiveEffCost st ∧
          totalLiveCount st1 = totalLiveCount st ∧
          st1.metaAreas.length = st.metaAreas.length ∧
          dynamicRootRegions st1 = dynamicRootRegions st ∧
          st1.ctx.active = st.ctx.active ∧ Cost.GroupsGrpMono st.groups st1.groups ∧
          sf.readReg32 .x0 = BitVec.ofNat 32 idx ∧ idx ≤ 31 ∧
          (∃ g' ∈ st1.groups, ∃ hAct : sc < st1.ctx.active.length, ∃ hIdx : idx < g'.slots.length,
            g'.sc = sc ∧
            req + 4 ≤ g'.stride ∧
            g'.metaPtr = st1.ctx.active[sc]'hAct ∧
            g'.slots[idx]'hIdx = .claimed ∧
            (g'.isMmapped = true →
              ∀ a : BitVec 64, InRegion (g'.slotStart idx) g'.stride a → st1.byteVal a = 0#8)) ∧
          sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
          sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
          sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
          sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
          sf.readReg64 .x27 = s.readReg64 .x27 ∧ sf.readReg64 .x28 = s.readReg64 .x28 ∧
          sf.readReg64 .x29 = r29 ∧ sf.readReg64 .lr = ret_pc ∧
          P_f = (SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗
            MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
            MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hPermPre :
      (SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame) =
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗ Frame) := by
    generalize SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 = S8
    generalize MallocngRoTablesA (rawAllocatorAddrs rawMpl) = RO
    generalize MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st = CS
    ac_rfl
  conv => arg 4; rw [hPermPre]
  apply sepWP_coreSt_wf; intro hwf
  obtain ⟨hIdx, hIdx32, hNotMmap, hMetaLenEq, hLiveCntEq, hDynEq, hwf1, hg'Mem, hBmFoc, hBmAbs, hProtEq, hMapEq⟩ :=
    claimFreeAvailInflight_absorb hwf hg hAvNe
  have hEffEq := claimFreeAvail_effCost_eq hwf hg hAvNe
  have hStride := req_add_four_le_stride_of_avail hwf hg hScEq hsc hReq hAvNe
  obtain ⟨hIsoNe, hBic, hIso, hHashLt, hZHash, hDbVal, _⟩ := fastPop_bv_props hAvNe
  have hDbEa : (rawAllocatorAddrs rawMpl).debruijnFree +
      BitVec.ofNat 64 ((((-g.availMask) &&& g.availMask) * 0x076be629#32) >>> 27).toNat =
    (rawAllocatorAddrs rawMpl).debruijnFree + BitVec.zeroExtend 64
      ((0#32 + (0#32 - (0#32 - g.availMask &&& g.availMask) &&&
        (0#32 - g.availMask &&& g.availMask)) * 124511785#32) >>> 27) := by
    rw [hIso, hZHash]
  have hZTr : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.ofNat 64 ((((-g.availMask) &&& g.availMask) * 0x076be629#32) >>> 27).toNat)) =
      BitVec.ofNat 64 ((((-g.availMask) &&& g.availMask) * 0x076be629#32) >>> 27).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hw0' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 0#5)) = g.availMask := hw0
  have hSp0Al : (sp0 &&& 15#64 == 0#64) = true := spAligned_of_sub96 hsp hsAl
  obtain ⟨RestDb, hRoDb⟩ := split_roTables_debruijnFree (rawAllocatorAddrs rawMpl) hHashLt
    (SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗ Frame)
  conv => arg 4; rw [coreSt_eq_parts hwf, hBmFoc, GroupDesc.metaBytes_pointsTo, hRoDb, hDbEa]; simp only [SlotSaved8, sepConj_assoc]
  dsimp only [allocSlotOff_fast_pop] at hpc
  iterate 2 wp_step
  wp_str32_cl m hm hcl hcl1
  wp_steps
  let idx := ctz32DeBruijn g.availMask
  let newAvail := g.availMask - ((-g.availMask) &&& g.availMask)
  let g' := mkReplaceSlotGroup g idx newAvail .claimed
  let val' := writeBytesToMap st.byteVal g.metaPtr g'.metaBytes
  let st1 := mkReplaceSlotSt st g idx newAvail .claimed val' st.liveMap
  have hAct1 : sc < st1.ctx.active.length := by
    change sc < st.ctx.active.length; rw [hwf.ctx_lens.1]; exact hsc
  have hIdx' : idx < g'.slots.length := by simpa [g', mkReplaceSlotGroup] using hIdx
  have hClaimed : g'.slots[idx]'hIdx' = .claimed := by simp [g', mkReplaceSlotGroup]
  have hIdxW32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 idx)) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : idx < 256), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  refine SepWP.done (by simp) (by simp [hrun])
    ⟨st1, idx, by simp [hrun], by simp, by simpa [State.spAligned, hsp] using hSp0Al,
     (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]), rfl, rfl, hEffEq, hLiveCntEq, hMetaLenEq, hDynEq, rfl,
     groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _),
     by simpa [State.readReg32, BitVec.truncate_eq_setWidth, hDbVal] using hIdxW32,
     by omega,
     ⟨g', hg'Mem, hAct1, hIdx', hScEq, hStride, (hHead hAct1).symm, hClaimed,
      fun hMm => by rw [hNotMmap] at hMm; cases hMm⟩,
     by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
     by simp, by simp, by simp, by simp, ?_⟩
  simp only [State.setPC, State.setMem, State.setPState, State.writeReg64]
  have hFix : ∀ bv, MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl)
      (mkReplaceSlotSt st g (ctz32DeBruijn g.availMask) (g.availMask - (-g.availMask &&& g.availMask))
        .claimed bv st.liveMap) = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st := fun _ => rfl
  have hPermPost :
      (SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st1 ∗ Frame) =
      (MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st1 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 ∗ Frame) := by
    generalize SlotSaved8 sp0 r29 ret_pc r21 r22 r23 r24 r25 r26 = S8
    generalize MallocngRoTablesA (rawAllocatorAddrs rawMpl) = RO
    generalize MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st1 = CS1
    ac_rfl
  conv => lhs; try rw [hBic]
  (conv => rhs; rw [hPermPost]; dsimp only [st1, val', g', newAvail, idx]; rw [coreSt_eq_parts hwf1, ← hBmAbs, ← hProtEq, ← hMapEq, hFix]; dsimp only [mkReplaceSlotSt, mkReplaceSlotGroup]; rw [GroupDesc.metaBytes_pointsTo, hRoDb, hDbEa]; simp only [SlotSaved8, sepConj_assoc]); simp only [hIso, hZHash]; rfl


end CaseStudies.AlloyRlp.Proofs.Raw
