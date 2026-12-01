module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual nested suffix through RET with every caller field, complete
recursive stack and next core. The metadata/recursive history remains an
internal composition obligation, never a public decoder premise. -/
theorem raw_slot_nested_full [RlpRawPlaced]
    (sc req cnt' inflight peakCount : Nat) (hsc : sc < 48) (hv : ValidNestedCnt sc cnt')
    (γ : GhostName) (tp brkStart m : BitVec 64) 
    (liveCost peakCost : Nat) (st0 st2 : MallocngSt) (s0 s_ret : State)
    (pSc pIdx : Nat) (pg : GroupDesc) (F : SepProp)
    (hpSc24 : pSc ≤ 24) (hscLtP : sc < pSc)
    (hNeedNom : cnt' * slotStride sc + 12 ≤ nominalSlotCap pSc)
    (hpSc : pg.sc = pSc) (hpg : pg ∈ st2.groups)
    (hpIdx : pIdx < pg.slots.length) (hClaimed : pg.slots[pIdx]'hpIdx = .claimed)
    (hpScA : pSc < st2.ctx.active.length)
    (hPgMetaEq : pg.metaPtr = st2.ctx.active[pSc]'hpScA)
    (hAct0 : ∀ h : sc < st2.ctx.active.length, st2.ctx.active[sc]'h = 0#64)
    (hRes : st2.reservedMetas = m :: st0.reservedMetas)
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
    (hcl_r : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s_ret.mem)
    (hReq : req ≤ nominalSlotCap sc)
    (hRel : st2.liveMap = st0.liveMap ∧ totalLiveEffCost st2 = totalLiveEffCost st0 ∧
      totalLiveCount st2 = totalLiveCount st0 ∧
      st2.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101))
    (hLow : ∀ k, k < sc → ∀ hk1 : k < st2.ctx.active.length,
      ∀ hk0 : k < st0.ctx.active.length, st2.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0)
    (hNo : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st2) s0.mem s_ret.mem)
    (hDelta : MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1))
      (allocSlotPlacedByteBound sc peakCount) s0.mem s_ret.mem)
    (hGroups : totalClaimedSlots st0 = 0 → ∀ U, peakCount ≤ U →
      Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st2.groups)
    (hProc : MallocngProcPreserved s0 s_ret) :
    let A := rawAllocatorAddrs rawMpl
    let Saved := AllocSlotSaved12 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
      (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x21) (s0.readReg64 .x22)
      (s0.readReg64 .x23) (s0.readReg64 .x24) (s0.readReg64 .x25) (s0.readReg64 .x26)
      (s0.readReg64 .x27) (s0.readReg64 .x28)
    let Scratch := stackFrameAt (s0.sp - 96#64) (allocSlotDepthBound sc * 96 + 224)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s_ret
      (Saved ∗ Scratch ∗ F ∗ MallocngRoTablesA A ∗ (m ↦ₛ List.replicate 40 0#8) ∗
        MallocngCoreStInflightA ((inflight + 1) + 1) γ A brkStart s_ret.brk liveCost peakCost st2 ∗
        MallocngRuntime A tp)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        RawSlotPureStatePres s_ret sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawSlotFullPostProp sc req inflight γ tp brkStart liveCost peakCost peakCount st0 s0 sf ∗ F))
      (fun _ => ⌜False⌝) := by
  intro A Saved Scratch
  let Core := MallocngCoreStInflightA ((inflight + 1) + 1) γ A brkStart s_ret.brk liveCost peakCost st2
  let Rest := Saved ∗ Scratch ∗ F ∗ MallocngRoTablesA A ∗ (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRuntime A tp
  have hPre : (Saved ∗ Scratch ∗ F ∗ MallocngRoTablesA A ∗ (m ↦ₛ List.replicate 40 0#8) ∗ Core ∗
      MallocngRuntime A tp) = Core ∗ Rest := by dsimp only [Rest]; ac_rfl
  rw [hPre]
  apply sepWP_coreSt_wf
  intro hwf
  have hscA : sc < st2.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have ht := raw_slot_nested_return sc cnt' (inflight + 1) hsc hv γ tp brkStart m st0.reservedMetas
    liveCost peakCost st2 s0 s_ret pSc pIdx pg (Scratch ∗ F) hpSc24 hscLtP hNeedNom hpSc hpg hpIdx
    hClaimed hpScA hPgMetaEq hAct0 hRes hpc_r hrun_r hsp_r0 hal_r hvr hw0_r hw25_r
    h19r h20r h21r h22r h23r h24r h26r h28r hcl_r
  refine SepWP.weaken_pre (by dsimp only [Rest, Saved, Core, A]; sep_entail) (SepWP.mono ht ?_)
  rintro sf Qf _ _ ⟨⟨hsp_f, hcs_f, hp, hcl_f, h0_f⟩, hQf⟩
  refine ⟨⟨hsp_f, hcs_f, hp, hcl_f⟩, Entails.trans hQf ?_⟩
  apply Entails.sepExists_elim
  intro next
  apply Entails.pure_left
  rintro ⟨⟨off, actB, slotBs, hscU, _, hActB, _, hNext⟩, hEff, hCnt, _⟩
  subst next
  have hFields := raw_slot_nested_full_fields hscU hscA hsc hReq hv.1 hv.2.1 hActB
    hwf.groups_nodup.1 hpg hRel hLow hNo hDelta hGroups hProc hp h0_f hEff hCnt
  dsimp only [rawSlotFullPostProp]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply Entails.sepExists_right (rawSlotNestedState st2 m (pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
    sc (cnt' - 1) actB pg pIdx slotBs st0.reservedMetas hscU)
  apply Entails.sepExists_right 0
  apply Entails.pure_right hFields
  have hJoin := saved12_rejoin_stackFrame s0 sc (s0.readReg64 .x29) (s0.readReg64 .x30)
    (s0.readReg64 .x19) (s0.readReg64 .x20) (s0.readReg64 .x21) (s0.readReg64 .x22)
    (s0.readReg64 .x23) (s0.readReg64 .x24) (s0.readReg64 .x25) (s0.readReg64 .x26)
    (s0.readReg64 .x27) (s0.readReg64 .x28)
  refine Entails.trans (Q := (Saved ∗ Scratch) ∗ MallocngRoTablesA A ∗ MallocngRuntime A tp ∗
      MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk liveCost peakCost
        (rawSlotNestedState st2 m (pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
          sc (cnt' - 1) actB pg pIdx slotBs st0.reservedMetas hscU) ∗ F) ?_ ?_
  · apply Entails.of_eq
    dsimp only [Saved, Scratch, A]
    simp only [sepConj_assoc]
    ac_rfl
  · simpa only [Saved, Scratch, A] using sepConj_mono_left (Q := MallocngRoTablesA A ∗ MallocngRuntime A tp ∗
      MallocngCoreStInflightA (inflight + 1) γ A brkStart sf.brk liveCost peakCost
        (rawSlotNestedState st2 m (pg.slotStart pIdx + BitVec.ofNat 64 (16 * off))
          sc (cnt' - 1) actB pg pIdx slotBs st0.reservedMetas hscU) ∗ F) hJoin

end CaseStudies.AlloyRlp.Proofs.Raw
