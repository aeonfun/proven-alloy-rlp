module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Root-group execution with the complete alloc_slot caller post. The
metadata history remains an internal composition argument. Every concrete
instruction from root entry to restoring RET is proved by root_complete. -/
theorem raw_slot_root_full [RlpRawPlaced] (entry root : State) (st0 st : MallocngSt)
    (sc req cnt inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (m tp : BitVec 64)
    (F : SepProp) (hsc : sc < 48) (hscU : sc < st.ctx.usageByClass.length)
    (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hgt : 2048 < cnt * slotStride sc + 16) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hcnt : cnt = Cost.cntSel sc (st.ctx.usageByClass[sc]'hscU).toNat)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hRes : st.reservedMetas = m :: st0.reservedMetas)
    (hRel : st.liveMap = st0.liveMap ∧ totalLiveEffCost st = totalLiveEffCost st0 ∧
      totalLiveCount st = totalLiveCount st0 ∧
      st.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101))
    (hActLow : ∀ k, k < sc → ∀ hk1 : k < st.ctx.active.length,
      ∀ hk0 : k < st0.ctx.active.length, st.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0)
    (hNo : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st) entry.mem root.mem)
    (hDelta : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) entry.mem root.mem)
    (hGroups : totalClaimedSlots st0 = 0 → ∀ U, peakCount ≤ U →
      Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st.groups)
    (hUse : totalClaimedSlots st0 = 0 → (st.ctx.usageByClass[sc]'hscU).toNat ≤ peakCount)
    (hUse6 : (st.ctx.usageByClass[sc]'hscU).toNat ≤ peakCount + 6)
    (hProc : MallocngProcPreserved entry root)
    (hpc : root.pc = rawPl26.base + allocSlotOff_root) (hrun : root.status = .Running)
    (hsp : root.sp = entry.sp - 96#64) (hsAl : root.spAligned = true) (htp : root.tpidrEl0 = tp)
    (hvr : calleeSavedVRegs root = calleeSavedVRegs entry)
    (hx0 : root.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx2 : root.readReg64 .x2 = st.ctx.usageByClass[sc]'hscU)
    (hx4 : root.readReg64 .x4 = 4096#64) (hx6 : root.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
    (hx19 : root.readReg64 .x19 = m) (hx20 : root.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : root.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : root.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : root.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : root.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : root.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : root.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl root.mem) :
    let A := rawAllocatorAddrs rawMpl
    let Saved := AllocSlotSaved12 entry.sp (entry.readReg64 .x29) (entry.readReg64 .x30)
      (entry.readReg64 .x19) (entry.readReg64 .x20) (entry.readReg64 .x21) (entry.readReg64 .x22)
      (entry.readReg64 .x23) (entry.readReg64 .x24) (entry.readReg64 .x25) (entry.readReg64 .x26)
      (entry.readReg64 .x27) (entry.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (entry.readReg64 .lr) root
      (MallocngCoreStInflightA (inflight + 1) γ A entry.brkStart root.brk liveCost peakCost st ∗
       (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRuntime A tp ∗
       stackFrameAt (entry.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) ∗ Saved ∗
       MallocngRoTablesA A ∗ F)
      (sepPostState (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        physPlusRw sf = physPlusRw root ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => ⌜∃ mb len, len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
          len ≤ 1048576 ∧ RawSlotRootMapping root sf mb len⌝ ∗ rawSlotFullPostProp sc req inflight γ tp entry.brkStart
          liveCost peakCost peakCount st0 entry sf ∗ F))
      (fun sf => ⌜∃ len, len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
        len ≤ 1048576 ∧ RawSlotRootMapOom root sf len⌝) := by
  intro A Saved
  apply sepWP_coreSt_wf
  intro hwf
  have hwfr : MallocngWFInflight (inflight + 1) A.base root.brkStart root.brk liveCost peakCost st := by
    rw [hProc.2.2.2.1]; exact hwf
  let Tail := stackFrameAt (entry.sp - 96#64 - 224#64) (allocSlotDepthBound sc * 96)
  let RF := Tail ∗ MallocngRoTablesA A ∗ F
  have hd := allocSlotDepthBound_le_three sc
  have hStk : stackFrameAt (entry.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) =
      stackFrame root 224 ∗ Tail := by
    rw [stackFrameAt_split_top (entry.sp - 96#64) 224 _ (by omega) (by omega),
      solver_stackFrameAt_eq_memRegion (entry.sp - 96#64) 224 (by omega)]
    dsimp only [Tail, stackFrame]
    rw [hsp, show allocSlotDepthBound sc * 96 + 224 - 224 = allocSlotDepthBound sc * 96 by omega]
  have hr := raw_slot_root_complete root entry st sc req cnt (inflight + 1) liveCost peakCost γ m tp
    st0.reservedMetas RF hsc hscU hReq hlo hhi hgt hprod h25 hcnt hAct hRes
    hpc hrun hsp hsAl htp hvr hx0 hx2 hx4 hx6 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27 hcl
  refine SepWP.weaken_pre ?_ (SepWP.mono hr ?_)
  · apply Entails.of_eq
    dsimp only [RF, A, Saved]
    rw [hStk, hProc.2.2.2.1]
    ac_rfl
  rintro sf Q _ _ ⟨⟨hspf, hcs, hpot, hclf, h0f⟩, hQ⟩
  have hf : Q ⊢
      (⌜∃ mb len, len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
        len ≤ 1048576 ∧ RawSlotRootMapping root sf mb len⌝ ∗
       (rawSlotFullPostProp sc req inflight γ tp entry.brkStart liveCost peakCost peakCount st0 entry sf ∗ F)) := by
    apply Entails.trans hQ
    apply Entails.sepExists_elim; intro cf
    apply Entails.sepExists_elim; intro len
    apply Entails.sepExists_elim; intro mb
    apply Entails.sepExists_elim; intro actB
    apply Entails.sepExists_elim; intro unmap
    apply Entails.sepExists_elim; intro bounces
    apply Entails.sepExists_elim; intro seq
    apply Entails.pure_left
    rintro ⟨hOk, hRq, hRB, hMap, hActB, hEff, hCount, hZero⟩
    apply Entails.pure_right ⟨mb, len, hRB, hOk.2.2.2.2.1, hMap⟩
    let next := rawSlotRootState st m mb sc (cf - 1) (len / 4096) actB
      (st.ctx.mmapCounter + 1#32) unmap bounces seq st0.reservedMetas hscU
    have hFields := raw_slot_root_full_fields hscU (hwf.ctx_lens.1 ▸ hsc) hsc hReq hRel hActLow
      hNo hDelta hGroups hUse hUse6 hProc h0f hOk hRq hRB hMap hEff hCount hZero
    dsimp only [rawSlotFullPostProp]
    simp only [sepExists_sepConj_left, sepConj_assoc]
    apply Entails.sepExists_right next
    apply Entails.sepExists_right 0
    apply Entails.pure_right hFields
    have hs := saved12_rejoin_stackFrame entry sc
      (entry.readReg64 .x29) (entry.readReg64 .x30) (entry.readReg64 .x19) (entry.readReg64 .x20)
      (entry.readReg64 .x21) (entry.readReg64 .x22) (entry.readReg64 .x23) (entry.readReg64 .x24)
      (entry.readReg64 .x25) (entry.readReg64 .x26) (entry.readReg64 .x27) (entry.readReg64 .x28)
    have hbrk : sf.brk = root.brk := hMap.2.2.2.2.1
    rw [hbrk, hProc.2.2.2.1]
    dsimp only [RF]
    refine Entails.trans (Q := (Saved ∗
      stackFrameAt (entry.sp - 96#64) (allocSlotDepthBound sc * 96 + 224)) ∗
      MallocngRoTablesA A ∗ MallocngRuntime A tp ∗
      MallocngCoreStInflightA (inflight + 1) γ A entry.brkStart root.brk liveCost peakCost next ∗ F) ?_ ?_
    · apply Entails.of_eq
      rw [hStk]
      dsimp only [Saved, A]
      ac_rfl
    · exact sepConj_mono_left hs

  exact ⟨⟨hspf, hcs, hpot, hclf⟩, hf⟩

end CaseStudies.AlloyRlp.Proofs.Raw
