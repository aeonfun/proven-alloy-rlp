module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNullRoot
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Original alloc_slot entry through actual singleton dequeue, metadata,
root construction and restoring RET. The complete caller post and physical
accounting follow from the original heap; no callee execution is assumed. -/
theorem raw_slot_singleton_root_return [RlpRawPlaced]
    {sc req inflight : Nat} (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    {γ : GhostName} {tp : BitVec 64} {liveCost peakCost peakCount : Nat} {st : MallocngSt} {g : GroupDesc}
    (hInflight : inflight + allocSlotDepthBound sc ≤ 6) (hCount : totalLiveCount st ≤ peakCount)
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hFr0 : g.freedMask = 0#32) (hNx : g.next = g.metaPtr)
    (hRoot : ∀ hu : sc < st.ctx.usageByClass.length,
      2048 < Cost.cntSel sc (st.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16)
    (s0 : State) (hpc : s0.pc = rawPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hw0 : (s0.readReg32 .x0).toNat = sc) (hx1 : (s0.readReg64 .x1).toNat = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
         s0.brkStart s0.brk liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocSlotPlacedByteBound sc peakCount ∧
        s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocSlotPlacedByteBound sc peakCount)
        (fun sf => rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf ∗
          (if sf.brk = s0.brk then emp else
            memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))))
      (fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝) := by
  rw [stackFrame_open_allocSlot s0 sc]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro ws
  apply SepWP.pure_elim; intro hWsLen
  obtain ⟨u29, u30, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, hWsEq⟩ :=
    pointsToWords64_12_eq_slotSaved s0.sp ws hWsLen
  rw [hWsEq]
  let A := rawAllocatorAddrs rawMpl
  let StkRest := stackFrameAt (s0.sp - 96#64) (allocSlotDepthBound sc * 96 + 224)
  let EntryFrame := SlotSaved4 s0.sp u19 u20 u27 u28 ∗ StkRest ∗ MallocngRoTablesA A ∗ MallocngRuntime A tp
  have hpre : ((SlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗ SlotSaved4 s0.sp u19 u20 u27 u28) ∗
      StkRest ∗ MallocngRoTablesA A ∗
      MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗ MallocngRuntime A tp) =
    SlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
      MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗ EntryFrame := by
    dsimp only [EntryFrame]; ac_rfl
  rw [hpre]
  refine raw_slot_seq_loaded hcl
    (SepWP.mono (raw_slot_entry_to_030 hsc s0 EntryFrame hpc hrun hsp hw0 hx1 hcl)
      (fun _ _ _ _ h => h) (oom' := fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝)
      (by intro sf R _ ho; simp at ho)) ?_
  rintro s1 P1 hpc1 hrun1 ⟨hActIx, _, hsp1, hal1, hpsp1, h1_1, h2_1, h3_1,
    h21_1, h22_1, h23_1, h25_1, h19_1, h20_1, h27_1, h28_1, hlr_1, rfl⟩ hcl1
  let Saved8 := SlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
    (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
    (s0.readReg64 .x25) (s0.readReg64 .x26)
  let ZFrame := Saved8 ∗ StkRest ∗ MallocngRoTablesA A ∗ MallocngRuntime A tp
  have hz := raw_slot_030_deq_singleton_to_ag (inflight := inflight) (γ := γ) (brkStart := s0.brkStart)
    (liveCost := liveCost) (peakCost := peakCost) (u19 := u19) (u20 := u20) (u27 := u27) (u28 := u28)
    hsc hg hScEq hHead hAv0 hFr0 hNx s1 ZFrame hpc1 hrun1 hsp1 hal1 h1_1
    (h2_1.trans (hHead hActIx)) h3_1 h22_1 h23_1 hcl1
  have hz' := SepWP.mono hz (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre (by dsimp only [ZFrame, EntryFrame, Saved8]; sep_entail)
    (raw_slot_seq_loaded hcl1 hz' ?_)
  rintro s2 P2 hpc2 hrun2 ⟨st1, _, hsp2, hal2, hpsp2, hPres, hClaim, hUsage, hInit, hAct1, hr2, rfl⟩ hcl2
  have hp2 := hpsp1.trans hpsp2
  have hCount1 : totalLiveCount st1 ≤ peakCount := by rw [hPres.2.2.2.1]; exact hCount
  have hRoot1 : ∀ hu : sc < st1.ctx.usageByClass.length,
      2048 < Cost.cntSel sc (st1.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16 := by
    intro hu
    simpa only [hUsage] using hRoot (hUsage ▸ hu)
  have hg := raw_slot_group_root_return s0 s2 st st1 sc req inflight liveCost peakCost peakCount γ tp emp
    hsc hReq hInflight hCount1 hAct1 hPres (by intro h; rw [hClaim]; exact h) hRoot1 hpc2 hrun2 hsp2 hal2 htp hp2
    ((hr2 .x21 (by decide) (by decide) (by decide) (by decide)).trans h21_1) ((hr2 .x22 (by decide) (by decide) (by decide) (by decide)).trans h22_1) ((hr2 .x23 (by decide) (by decide) (by decide) (by decide)).trans h23_1)
    ((hr2 .x25 (by decide) (by decide) (by decide) (by decide)).trans h25_1) hcl2
  have hg' := SepWP.mono hg (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      have ho' := raw_slot_group_root_oom_before_entry hp2 ho.1
      exact ⟨by simpa only [RawSlotGroupRootOom, RawMetaUpgrade, hPres.2.2.2.2.2.1] using ho', ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.mono hg' ?_)
  · apply Entails.of_eq
    dsimp only [ZFrame, Saved8, StkRest, AllocSlotSaved12, SlotSaved8, SlotSaved4, A]
    rw [h19_1, h20_1, h27_1, h28_1, hpsp2.1.2.1]
    simp only [sepConj_emp]
    ac_rfl
  rintro sf Qf _ _ ⟨hf, hQf⟩
  refine ⟨hf, Entails.trans hQf ?_⟩
  rw [hp2.1.2.1, hInit]
  dsimp only [rawSlotFullPostProp]
  simp only [sepConj_emp, sepExists_sepConj_left, sepConj_assoc]
  exact Entails.refl _


end CaseStudies.AlloyRlp.Proofs.Raw
