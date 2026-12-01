module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotCountToNested

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual inlined group entry through metadata/count, nested recursive
allocation and full restoring RET. The local recursion hypothesis is used
only at the strictly smaller parent depth. Every mapping token is retained. -/
theorem raw_slot_group_nested_return [RlpRawPlaced] (saved entry : State) (st0 st : MallocngSt)
    (sc req inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (F : SepProp) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hInflight : inflight + allocSlotDepthBound sc ≤ 6) (hCount : totalLiveCount st ≤ peakCount)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hPres : AllocSlotStPres sc st0 st)
    (hClaim : totalClaimedSlots st0 = 0 → totalClaimedSlots st = 0)
    (hNested : ∀ hu : sc < st.ctx.usageByClass.length,
      Cost.cntSel sc (st.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16 ≤ 2048)
    (hRec : ∀ pSc, pSc < 48 → allocSlotDepthBound pSc < allocSlotDepthBound sc → RawSlotRecursiveStmt pSc)
    (hpc : entry.pc = rawPl26.base + allocSlotOff_ag) (hrun : entry.status = .Running)
    (hsp : entry.sp = saved.sp - 96#64) (hsAl : entry.spAligned = true)
    (htp : saved.tpidrEl0 = tp) (hp : RawSlotPureStatePres saved entry)
    (hx21 : entry.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : entry.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : entry.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx25 : entry.readReg64 .x25 = BitVec.ofNat 64 req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl entry.mem) :
    let A := rawAllocatorAddrs rawMpl
    let Saved := AllocSlotSaved12 saved.sp (saved.readReg64 .x29) (saved.readReg64 .x30)
      (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21) (saved.readReg64 .x22)
      (saved.readReg64 .x23) (saved.readReg64 .x24) (saved.readReg64 .x25) (saved.readReg64 .x26)
      (saved.readReg64 .x27) (saved.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (saved.readReg64 .lr) entry
      (MallocngCoreStInflightA inflight γ A saved.brkStart entry.brk liveCost peakCost st ∗
       MallocngRuntime A tp ∗
       stackFrameAt (saved.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) ∗ Saved ∗
       MallocngRoTablesA A ∗ F)
      (sepPostState (RawSlotRecursiveStable sc peakCount saved)
        (fun sf => rawSlotRecursivePost sc req inflight γ tp saved.brkStart liveCost peakCost peakCount st0 saved sf ∗ F))
      (fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝) := by
  intro A Saved
  have hd := allocSlotDepthBound_le_three sc
  let Tail := stackFrameAt (saved.sp - 96#64 - 224#64) (allocSlotDepthBound sc * 96)
  let EF := Saved ∗ Tail ∗ F
  have hStack : stackFrameAt (saved.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) =
      stackFrame entry 224 ∗ Tail := by
    rw [stackFrameAt_split_top (saved.sp - 96#64) 224 _ (by omega) (by omega),
      solver_stackFrameAt_eq_memRegion (saved.sp - 96#64) 224 (by omega)]
    dsimp only [Tail, stackFrame]
    rw [hsp, show allocSlotDepthBound sc * 96 + 224 - 224 = allocSlotDepthBound sc * 96 by omega]
  have hm := raw_slot_group_to_count entry st sc inflight liveCost peakCost peakCount γ tp
    hsc (by omega) hCount hpc hrun hsAl (hp.1.1.2.2.1.trans htp) hx21 hx22 hx23 hcl
  have hm' := SepWP.mono hm (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨.before hPres hp (.root (Or.inl ho.1)), ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.seq (raw_slot_frame_state (F := EF) hm') ?_)
  · apply Entails.of_eq
    dsimp only [EF, A, Saved]
    rw [hp.1.1.2.2.2.1, hStack]
    ac_rfl
  rintro count Q hpcc hrunc ⟨⟨hspc, hprocc, hpotc, hclc⟩, hQ⟩
  apply SepWP.weaken_pre hQ
  conv =>
    arg 4
    unfold rawSlotGroupCountStorage
    simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro sm
  apply SepWP.exists_elim; intro sr
  apply SepWP.exists_elim; intro st1
  apply SepWP.exists_elim; intro m
  apply SepWP.pure_elim; intro hh
  obtain ⟨hu, cnt, hc⟩ := hh.count
  rcases hc with ⟨hlo, hhi, hprod, h25, hsm, hc1, hraw, hspcr, halcr, hpscr,
    h19c, h2c, h4c, h20c, h21c, h23c, h22c, h24c, h27c, hregs⟩
  rcases hh.entryCall with ⟨hsmsp, hsmps, hsmmem, h24m, h26m, h27m, hlrm, hregm⟩
  have h25c : count.readReg64 .x25 = BitVec.ofNat 64 req :=
    (hregs .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hh.metadata.2.1.2.2.2.2.2.2.1.trans
        ((hregm .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx25))
  have hnested : Cost.cntBump sc cnt * slotStride sc + 16 ≤ 2048 := by
    rw [hraw]
    change Cost.cntSel sc (st1.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16 ≤ 2048
    simpa only [hh.caller.usage] using hNested (hh.caller.usage ▸ hu)
  let Token := if count.brk = sm.brk then emp else
    memMapped sm.brk (if st.ctx.initDone = 0#32 then 8192 else 4096)
  let CP := MallocngCoreStInflightA (inflight + 1) γ A sm.brkStart count.brk liveCost peakCost st1 ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRuntime A tp ∗ stackFrame sm 224 ∗ Token ∗ MallocngRoTablesA A ∗ EF
  refine SepWP.weaken_pre (P' := CP) (by dsimp only [CP, Token, A]; sep_entail) ?_
  apply sepWP_coreSt_wf
  intro hwf
  have hAct1 : ∀ hi : sc < st1.ctx.active.length, st1.ctx.active[sc]'hi = 0#64 := by
    intro hi; simpa only [hh.caller.active] using hAct (hh.caller.active ▸ hi)
  have h26c : count.readReg64 .x26 = pageOf A.sizeClasses :=
    (hregs .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (hh.metadata.2.1.2.2.2.2.2.2.2.1.trans h26m)
  have hdsp := raw_slot_count_to_nested count sc cnt CP hsc hlo hhi hprod h25 hsm hc1
    hnested hpcc hrunc h20c h24c h4c
  have hdsp' := SepWP.mono hdsp (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.seq hdsp' ?_
  rintro sn P hpcN hrunN ⟨cnt', hcnt', hv, hmemN, hspN, halN, hpN, h0N, h20N, h28N, hregsN, rfl⟩
  have hb := raw_slot_nested_parent_bounds hsc hv hInflight
  have hProc : MallocngProcPreserved saved sn := MallocngProcPreserved.trans hp.1.1
    (MallocngProcPreserved.trans hprocc hpN.1.1)
  have hVr : calleeSavedVRegs sn = calleeSavedVRegs saved :=
    hpN.1.2.2.trans (hpscr.1.2.2.trans (hh.metadata.2.1.2.2.2.2.2.2.2.2.2.2.2.trans
      (hsmps.1.2.2.trans hp.1.2.2)))
  have hN := raw_slot_nested_invoke saved entry sm sr count sn st0 st st1 m tp
    sc req cnt' inflight liveCost peakCost peakCount γ (Token ∗ F)
    hsc hReq hv hInflight hCount hh hpN hp hPres hClaim hAct (hh.caller.active ▸ (hwf.ctx_lens.1 ▸ hsc))
    (hRec _ (by omega) hb.2.2.2.2.1)
    hpcN hrunN (hspN.trans (hspc.trans hsp)) (halN.trans (by simpa only [State.spAligned, hspc] using hsAl))
    htp hVr h0N
    ((hregsN .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19c) h20N
    ((hregsN .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21c)
    ((hregsN .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22c)
    ((hregsN .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23c)
    ((hregsN .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24c)
    ((hregsN .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26c) h28N
    (by simpa only [hmemN] using hclc)
  refine SepWP.weaken_pre ?_ (SepWP.mono hN ?_)
  · apply Entails.of_eq
    dsimp only [CP, EF, A, Saved]
    rw [hStack]
    dsimp only [stackFrame]
    rw [hsmsp, hsp, hpN.1.2.1, hsmps.1.1.2.2.2.1, hp.1.1.2.2.2.1]
    ac_rfl
  rintro sf Qf _ _ ⟨hf, hQf⟩
  refine ⟨hf, Entails.trans hQf ?_⟩
  change (rawSlotRecursivePost sc req inflight γ tp saved.brkStart liveCost peakCost peakCount st0 saved sf ∗ Token ∗ F) ⊢ _
  have hRepack : (rawSlotRecursivePost sc req inflight γ tp saved.brkStart liveCost peakCost peakCount st0 saved sf ∗ Token) ⊢
      rawSlotRecursivePost sc req inflight γ tp saved.brkStart liveCost peakCost peakCount st0 saved sf := by
    dsimp only [rawSlotRecursivePost]
    rw [sepExists_sepConj_left]
    apply Entails.sepExists_elim; intro Extra
    apply Entails.sepExists_right (Extra ∗ Token)
    exact Entails.of_eq (sepConj_assoc _ _ _)
  exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left hRepack)

end CaseStudies.AlloyRlp.Proofs.Raw
