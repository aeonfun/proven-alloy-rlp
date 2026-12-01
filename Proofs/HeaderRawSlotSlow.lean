module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotMask
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Complete actual nonallocating slow chain through dequeue/rotation,
mask scan, optional page-span bump, exclusive activation and bounces tail. -/
theorem raw_slot_slow_chain_to_208 [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 u19 u20 u27 u28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hSlow : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr)
    (s : State) (Rest : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_030) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx3 : s.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_fast_pop) s
      (SlotSaved4 sp0 u19 u20 u27 u28 ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
       (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest))
      (fun sf P_f =>
        ∃ st_f : MallocngSt, ∃ g_f ∈ st_f.groups,
          sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st_f ∧
          g_f.sc = sc ∧ g_f.availMask ≠ 0#32 ∧
          (∀ h1' : sc < st_f.ctx.active.length, st_f.ctx.active[sc]'h1' = g_f.metaPtr) ∧
          sf.readReg32 .x0 = g_f.availMask ∧ sf.readReg64 .x2 = g_f.metaPtr ∧
          sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
          sf.readReg64 .x27 = s.readReg64 .x27 ∧ sf.readReg64 .x28 = s.readReg64 .x28 ∧
          P_f = (SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
            (s.readReg64 .x27) (s.readReg64 .x28) ∗
            MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st_f ∗
            (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest)))
      (fun _ => ⌜False⌝) := by
  let S4 := SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
    (s.readReg64 .x27) (s.readReg64 .x28)
  refine raw_slot_seq_loaded hcl
    (raw_slot_030_slow_to_a8 hsc hg hScEq hHead hAv0 hSlow s
      (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest) hpc hrun hsp hsAl hx1 hx2 hx3 hx22 hx23 hcl) ?_
  rintro s2 P2 hpc2 hrun2 ⟨st2, g2, hg2, _, hsp2, hal2, hpsp2, hPres2, hg2Sc, hg2Av0, hg2FrNe,
    hHead2, hs2_x2, hr2, rfl⟩ hcl2
  have hs2_22 : s2.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx :=
    (hr2 .x22 (by decide) (by decide) (by decide) (by decide)).trans hx22
  have hs2_23 : s2.readReg64 .x23 = BitVec.ofNat 64 sc :=
    (hr2 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23
  have hSwap2 :
      (S4 ∗ MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s2.brk liveCost peakCost st2 ∗
        (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest)) =
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s2.brk liveCost peakCost st2 ∗
        (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ (S4 ∗ Rest))) := by
    dsimp only [S4]
    generalize SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
      (s.readReg64 .x27) (s.readReg64 .x28) = A
    generalize MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s2.brk liveCost peakCost st2 = B
    generalize MallocngRoTablesA (rawAllocatorAddrs rawMpl) = C
    ac_rfl
  refine SepWP.weaken_pre (Entails.of_eq hSwap2) ?_
  refine raw_slot_seq_loaded hcl2
    (raw_slot_a8_to_c8 hsc hg2 hg2Sc hHead2 hg2Av0 hg2FrNe s2
      (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ (S4 ∗ Rest)) hpc2 hrun2 hs2_x2 hs2_22 hs2_23 hcl2) ?_
  rintro s3 P3 hpc3 hrun3 ⟨st3, g3, hg3, _, hsp3, hal3, hpsp3, hPres3, hg3Sc, hg3Av0, hg3FrNe,
    hHead3, hs3_x2, hs3_w4, hr3, rfl⟩ hcl3
  have hs3_22 : s3.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx :=
    (hr3 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2_22
  have hs3_23 : s3.readReg64 .x23 = BitVec.ofNat 64 sc :=
    (hr3 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs2_23
  refine raw_slot_seq_loaded hcl3
    (raw_slot_c8_to_activate hsc hg3 hg3Sc hHead3 hg3Av0 hg3FrNe s3
      (S4 ∗ Rest) hpc3 hrun3 hs3_x2 hs3_w4 hs3_22 hs3_23 hcl3) ?_
  rintro s4 P4 hpc4 hrun4 ⟨st4, g4, hg4, _, hsp4, hal4, hpsp4, hPres4, hg4Sc, hg4Av0,
    hg4ActFrNe, hHead4, hs4_x2, hs4_22, _, rfl⟩ hcl4
  refine raw_slot_seq_loaded hcl4
    (raw_slot_activate hsc hg4 hg4Sc hHead4 hg4Av0 hg4ActFrNe s4
      (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ (S4 ∗ Rest)) hpc4 hrun4 hs4_x2 hcl4) ?_
  rintro s5 P5 hpc5 hrun5 ⟨st5, g5, hg5, _, hsp5, hal5, hpsp5, hPres5, _, hg5Sc, hg5AvNe,
    hHead5, hs5_x2, hs5_x0, hr5, rfl⟩ hcl5
  have hs5_22 : s5.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx :=
    (hr5 .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs4_22
  have hsp5_0 : s5.sp = sp0 - 96#64 := hsp5.trans (hsp4.trans (hsp3.trans hsp2))
  have hal5_0 : s5.spAligned = true := hal5.trans (hal4.trans (hal3.trans hal2))
  have hSwap5 :
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s5.brk liveCost peakCost st5 ∗
        (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ (S4 ∗ Rest))) =
      (S4 ∗ MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s5.brk liveCost peakCost st5 ∗
        (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest)) := by
    dsimp only [S4]
    generalize SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
      (s.readReg64 .x27) (s.readReg64 .x28) = A
    generalize MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s5.brk liveCost peakCost st5 = B
    generalize MallocngRoTablesA (rawAllocatorAddrs rawMpl) = C
    ac_rfl
  refine SepWP.weaken_pre (Entails.of_eq hSwap5) ?_
  refine SepWP.mono
    (raw_slot_bounces_tail hsc hg5 hg5Sc s5
      (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Rest) hpc5 hrun5 hsp5_0 hal5_0 hs5_x2 hs5_22 hcl5) ?_
  rintro sf P_f _ _ ⟨st6, hrun6, hsp6, hal6, hpsp6, hPres6, hGrp6, hAct6, hs6_x0, hs6_x2,
    hs6_19, hs6_20, hs6_27, hs6_28, hPf⟩
  refine ⟨st6, g5, hGrp6 ▸ hg5, hrun6, hsp6, hal6,
    hpsp2.trans (hpsp3.trans (hpsp4.trans (hpsp5.trans hpsp6))),
    hPres2.trans (hPres3.trans (hPres4.trans (hPres5.trans hPres6))),
    hg5Sc, hg5AvNe, fun h1' => by simpa [hAct6] using hHead5 (hAct6 ▸ h1'),
    by rw [State.readReg32, hs6_x0, hs5_x0, setWidth32_zeroExtend64],
    hs6_x2, hs6_19, hs6_20, hs6_27, hs6_28, hPf⟩


end CaseStudies.AlloyRlp.Proofs.Raw
