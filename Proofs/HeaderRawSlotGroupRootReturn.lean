module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotCountToRoot

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact terminal accounting for the internal root-group branch. The
metadata alternative is the existing actual metadata terminal predicate. -/
def RawSlotGroupRootOom (st : MallocngSt) (entry sf : State) (sc peakCount : Nat) : Prop :=
  RawMetaOom entry sf peakCount ∨
  (physPlusRw entry ≤ physPlusRw sf ∧ RawMetaUpgrade st entry sf ∧
    rwBytes sf.mem ≤ rwBytes entry.mem + 4096 + allocMetaPlacedByteBound peakCount ∧
    entry.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount ∧
    ∃ len, len ≤ Cost.mallocngRootGroupBoundAt peakCount ∧ MallocngNoGapOrPhys sf len)

/-- Original inlined group entry +640 through metadata, count dispatch,
root construction and restoring RET. The internal root-model guard selects
this branch; the final all-input decoder theorem still requires both root
and nested branches. All caller saves and accepted-brk tokens survive. -/
theorem raw_slot_group_root_return [RlpRawPlaced] (saved entry : State) (st0 st : MallocngSt)
    (sc req inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (F : SepProp) (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hInflight : inflight + allocSlotDepthBound sc ≤ 6) (hCount : totalLiveCount st ≤ peakCount)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hPres : AllocSlotStPres sc st0 st)
    (hClaim : totalClaimedSlots st0 = 0 → totalClaimedSlots st = 0)
    (hRoot : ∀ hu : sc < st.ctx.usageByClass.length,
      2048 < Cost.cntSel sc (st.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16)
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
      (sepPostState (fun sf => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw saved ≤ physPlusRw sf ∧
        rwBytes sf.mem ≤ rwBytes saved.mem + 4096 + allocSlotPlacedByteBound sc peakCount ∧
        saved.physMemAvail ≤ sf.physMemAvail + 4096 + allocSlotPlacedByteBound sc peakCount)
        (fun sf => rawSlotFullPostProp sc req inflight γ tp saved.brkStart liveCost peakCost peakCount st0 saved sf ∗
          (if sf.brk = entry.brk then emp else
            memMapped entry.brk (if st.ctx.initDone = 0#32 then 8192 else 4096)) ∗ F))
      (fun sf => ⌜RawSlotGroupRootOom st entry sf sc peakCount⌝) := by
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
    (oom' := fun sf => ⌜RawSlotGroupRootOom st entry sf sc peakCount⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨Or.inl ho.1, ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.seq (raw_slot_frame_state (F := EF) hm') ?_)
  · apply Entails.of_eq
    dsimp only [EF, A, Saved]
    rw [hp.1.1.2.2.2.1, hStack]
    ac_rfl
  rintro count Q hpcc hrunc ⟨⟨hspc, hprocc, hpotc, hclc⟩, hQ⟩
  apply SepWP.weaken_pre hQ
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
  have hroot : 2048 < Cost.cntBump sc cnt * slotStride sc + 16 := by
    rw [hraw]
    change 2048 < Cost.cntSel sc (st1.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16
    simpa only [hh.caller.usage] using hRoot (hh.caller.usage ▸ hu)
  let Token := if count.brk = sm.brk then emp else
    memMapped sm.brk (if st.ctx.initDone = 0#32 then 8192 else 4096)
  let CP := MallocngCoreStInflightA (inflight + 1) γ A sm.brkStart count.brk liveCost peakCost st1 ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRuntime A tp ∗ stackFrame sm 224 ∗ Token ∗ MallocngRoTablesA A ∗ EF
  refine SepWP.weaken_pre (P' := CP) (by dsimp only [CP, Token, A]; sep_entail) ?_
  apply sepWP_coreSt_wf
  intro hwf
  have hAct1 : ∀ hi : sc < st1.ctx.active.length, st1.ctx.active[sc]'hi = 0#64 := by
    intro hi; simpa only [hh.caller.active] using hAct (hh.caller.active ▸ hi)
  have hCount1 : totalLiveCount st1 ≤ peakCount := by rw [hh.caller.liveCount]; exact hCount
  have hUse6 : (st1.ctx.usageByClass[sc]'hu).toNat ≤ peakCount + 6 := by
    have hb := Cost.usage_le_live_add_claimed_of_active_zero hwf hu hAct1
    have hi := hwf.inflight_wf
    rw [hh.caller.reserved] at hi
    simp only [List.length_cons] at hi
    omega
  have hUse : totalClaimedSlots st0 = 0 → (st1.ctx.usageByClass[sc]'hu).toNat ≤ peakCount := by
    intro hCl
    have hb := Cost.usage_le_live_add_claimed_of_active_zero hwf hu hAct1
    have hCl1 : totalClaimedSlots st1 = 0 := by
      unfold totalClaimedSlots; rw [hh.caller.groups]; exact hClaim hCl
    rw [hCl1] at hb; omega
  have hdsp := raw_slot_count_to_root count sc cnt CP hsc hlo hhi hprod h25 hsm hc1
    hroot hpcc hrunc h20c h24c h4c
  have hdsp' := SepWP.mono hdsp (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotGroupRootOom st entry sf sc peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.seq hdsp' ?_
  rintro root P hpcr hrunr ⟨cnt', hcnt', hl', hh', hgt', hprod', h25', hmemr, hspr, halr,
    hpr, h0r, h6r, h20r, h28r, hrr, rfl⟩
  have hpermRSr : root.mem.perm = sr.mem.perm := hpr.2.2.trans hpscr.2.2
  have hpermMS : sm.mem.perm = saved.mem.perm := by rw [hsmmem]; exact hp.2.2
  have hProc : MallocngProcPreserved saved root := MallocngProcPreserved.trans hp.1.1
    (MallocngProcPreserved.trans hprocc hpr.1.1)
  have hRel : st1.liveMap = st0.liveMap ∧ totalLiveEffCost st1 = totalLiveEffCost st0 ∧
      totalLiveCount st1 = totalLiveCount st0 ∧
      st1.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101) := by
    refine ⟨hh.caller.liveMap.trans hPres.2.1, ?_, hh.caller.liveCount.trans hPres.2.2.2.1, ?_⟩
    · unfold totalLiveEffCost; rw [hh.caller.groups]; exact hPres.2.2.1
    · rw [← hPres.2.2.2.2.1]; exact hh.caller.metaAreas
  have hLow : ∀ k, k < sc → ∀ hk1 : k < st1.ctx.active.length,
      ∀ hk0 : k < st0.ctx.active.length, st1.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0 := by
    intro k hk hk1 hk0
    simpa only [hh.caller.active] using
      hPres.2.2.2.2.2.2.2.1 k hk (hh.caller.active ▸ hk1) hk0
  have hNo : MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st1)
      saved.mem root.mem := by
    intro a hm hs
    apply hh.noOrphan a
    · simpa only [hpermRSr] using hm
    · simpa only [hpermMS, hPres.2.2.2.2.2.1] using hs
  have hDelta : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) saved.mem root.mem :=
    mappedDelta_perm_right (mappedDelta_perm_left hpermMS hh.delta) hpermRSr
  have hGroups : totalClaimedSlots st0 = 0 → ∀ U, peakCount ≤ U →
      Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st1.groups := by
    intro _ U _ hU
    rw [hh.caller.groups]
    exact hPres.2.2.2.2.2.2.2.2 U hU
  have hCntSel : cnt' = Cost.cntSel sc (st1.ctx.usageByClass[sc]'hu).toNat := by
    rw [hcnt', hraw]; rfl
  have hRootSP : root.sp = saved.sp - 96#64 := hspr.trans (hspc.trans hsp)
  have hRootAl : root.spAligned = true := by
    simp only [State.spAligned, hRootSP]
    simpa only [State.spAligned, hsp] using hsAl
  have hRootV : calleeSavedVRegs root = calleeSavedVRegs saved :=
    hpr.1.2.2.trans (hpscr.1.2.2.trans (hh.metadata.2.1.2.2.2.2.2.2.2.2.2.2.2.trans
      (hsmps.1.2.2.trans hp.1.2.2)))
  have hR := raw_slot_root_full saved root st0 st1 sc req cnt' inflight liveCost peakCost peakCount γ m tp
    (Token ∗ F) hsc hu hReq hl' hh' hgt' hprod' h25' hCntSel hAct1
    (hh.caller.reserved.trans (congrArg (m :: ·) hPres.1)) hRel hLow hNo hDelta hGroups hUse hUse6 hProc
    hpcr hrunr hRootSP hRootAl (hProc.2.2.1.trans htp) hRootV h0r
    ((hrr .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2c)
    ((hrr .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4c)
    h6r ((hrr .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19c) h20r
    ((hrr .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21c)
    ((hrr .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22c)
    ((hrr .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23c)
    ((hrr .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24c)
    ((hrr .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h25c)
    ((hrr .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27c)
    (by simpa only [hmemr] using hclc)
  have hR' := SepWP.mono hR (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotGroupRootOom st entry sf sc peakCount⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      obtain ⟨len, hlen, h1M, hshort⟩ := ho.1
      obtain ⟨hpot, hup, hrw, hphys, hshort'⟩ := raw_slot_group_root_oom_accounting hh hpr hshort
      exact ⟨Or.inr ⟨hpot, hup, hrw, hphys, len,
        Cost.le_mallocngRootGroupBoundAt hsc hUse6 hlen h1M, hshort'⟩, ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.seq hR' ?_)
  · apply Entails.of_eq
    dsimp only [CP, EF, A, Saved]
    rw [hStack]
    dsimp only [stackFrame]
    rw [hsmsp, hsp]
    rw [hpr.1.2.1, hsmps.1.1.2.2.2.1, hp.1.1.2.2.2.1]
    ac_rfl
  rintro sf Qf hpcf hrunf ⟨⟨hspf, hcsf, hpotf, hclf⟩, hQf⟩
  apply SepWP.weaken_pre hQf
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨mb, len, hlen, h1M, hmap⟩
  obtain ⟨hpot, hrw, hphys⟩ := raw_slot_group_root_growth hh hpr hmap
  have hlenG := Cost.le_mallocngRootGroupBoundAt hsc hUse6 hlen h1M
  have hBound := allocSlotPlacedByteBound_root_add (sc := sc) hlenG
  have hrw0 : rwBytes entry.mem = rwBytes saved.mem := rwBytes_congr (fun a => congrFun hp.2.2 a)
  have hp0 : physPlusRw entry = physPlusRw saved := by simp only [physPlusRw, hrw0, hp.2.1]
  have hbrk : sf.brk = count.brk := hmap.2.2.2.2.1.trans hpr.1.2.1
  refine SepWP.done hpcf hrunf ⟨⟨hspf, hcsf, hclf, by simpa only [hp0] using hpot,
    by omega, by have he := hp.2.1; omega⟩, ?_⟩
  have hToken : Token = (if sf.brk = entry.brk then emp else
      memMapped entry.brk (if st.ctx.initDone = 0#32 then 8192 else 4096)) := by
    dsimp only [Token]
    rw [hbrk, hsmps.1.2.1]
  rw [hToken]
  dsimp only [rawSlotFullPostProp]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
