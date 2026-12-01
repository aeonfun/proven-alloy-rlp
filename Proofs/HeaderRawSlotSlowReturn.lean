module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotSlow
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual alloc_slot entry through restoring RET for all existing-group
zero-availability slow cases. Every branch guard is internal; group creation
is the remaining null-head/singleton-empty branch. -/
theorem raw_slot_slow_return [RlpRawPlaced]
    {sc req inflight : Nat} (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    {γ : GhostName} {tp brkStart : BitVec 64} {liveCost peakCost peakCount : Nat}
    {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hSlow : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr) (s0 : State)
    (hpc : s0.pc = rawPl26.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hw0 : (s0.readReg32 .x0).toNat = sc) (hx1 : (s0.readReg64 .x1).toNat = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
          brkStart s0.brk liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (fun sf Q => RawSlotPureStatePres s0 sf ∧
        (Q ⊢ rawSlotFullPostProp sc req inflight γ tp brkStart liveCost peakCost peakCount st s0 sf) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf) := by
  rw [stackFrame_open_allocSlot s0 sc]
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro ws
  apply SepWP.pure_elim; intro hWsLen
  obtain ⟨u29, u30, u19, u20, u21, u22, u23, u24, u25, u26, u27, u28, hWsEq⟩ :=
    pointsToWords64_12_eq_slotSaved s0.sp ws hWsLen
  rw [hWsEq]
  let StkRest := stackFrameAt (s0.sp - 96#64) (allocSlotDepthBound sc * 96 + 224)
  let EntryFrame := SlotSaved4 s0.sp u19 u20 u27 u28 ∗ StkRest ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp
  have hpre :
      ((SlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗ SlotSaved4 s0.sp u19 u20 u27 u28) ∗
        StkRest ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp) =
      SlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
        MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s0.brk liveCost peakCost st ∗ EntryFrame := by
    dsimp only [EntryFrame]
    ac_rfl
  rw [hpre]
  refine raw_slot_seq_loaded hcl (raw_slot_entry_to_030 hsc s0 EntryFrame hpc hrun hsp hw0 hx1 hcl) ?_
  rintro s1 P1 hpc1 hrun1 ⟨hAct, _, hs1_1_sp, hal1, hpsp1, hs1_1, hs1_2, hs1_3,
    hs1_21, hs1_22, hs1_23, hs1_25, hs1_19, hs1_20, hs1_27, hs1_28, hs1_lr, rfl⟩ hcl1
  let Saved := SlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
    (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
    (s0.readReg64 .x25) (s0.readReg64 .x26)
  let Rest := Saved ∗ StkRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp
  have he : (Saved ∗ MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
      brkStart s1.brk liveCost peakCost st ∗ EntryFrame) =
    SlotSaved4 s0.sp u19 u20 u27 u28 ∗
      MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        brkStart s1.brk liveCost peakCost st ∗
      (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest) := by
    dsimp only [EntryFrame, Rest]
    ac_rfl
  rw [he]
  refine raw_slot_seq_loaded hcl1
    (raw_slot_slow_chain_to_208 hsc hg hScEq hHead hAv0 hSlow s1 Rest
      hpc1 hrun1 hs1_1_sp hal1 hs1_1 (hs1_2.trans (hHead hAct)) hs1_3 hs1_22 hs1_23 hcl1) ?_
  rintro s2 P2 hpc2 hrun2 ⟨st2, g2, hg2, _, hsp2, hal2, hpsp2, hPres2,
    hg2Sc, hg2Av, hHead2, hw0_2, hx2_2, hr19, hr20, hr27, hr28, rfl⟩ hcl2
  have hpre2 :
      (SlotSaved4 s0.sp (s1.readReg64 .x19) (s1.readReg64 .x20)
        (s1.readReg64 .x27) (s1.readReg64 .x28) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        brkStart s2.brk liveCost peakCost st2 ∗
       (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest)) =
      Saved ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        brkStart s2.brk liveCost peakCost st2 ∗
       (SlotSaved4 s0.sp (s0.readReg64 .x19) (s0.readReg64 .x20)
        (s0.readReg64 .x27) (s0.readReg64 .x28) ∗ StkRest ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp) := by
    rw [hs1_19, hs1_20, hs1_27, hs1_28]
    dsimp only [Rest]
    ac_rfl
  rw [hpre2]
  exact raw_slot_fast_pop_full hsc hReq hg2 hg2Sc hHead2 hg2Av hPres2
    s0 s2 hpc2 hrun2 hsp2 hal2 (hpsp1.trans hpsp2)
    (hpsp2.2.2.trans hpsp1.2.2) hw0_2 hx2_2
    (hr19.trans hs1_19) (hr20.trans hs1_20) (hr27.trans hs1_27) (hr28.trans hs1_28) hcl2

end CaseStudies.AlloyRlp.Proofs.Raw
