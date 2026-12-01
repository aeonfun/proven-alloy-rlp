module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotActivate
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Actual active-mask dispatch, page-span bump or next-group rotation. -/

theorem raw_slot_c8_to_activate [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hFrNe : g.freedMask ≠ 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_c8) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = g.metaPtr) (hw4 : s.readReg32 .x4 = g.freedMask)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_activate) s
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧
          g1.sc = sc ∧ g1.availMask = 0#32 ∧
          ((2#32 <<< g1.activeIdx) - 1#32) &&& g1.freedMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          sf.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
            sf.readReg64 r = s.readReg64 r) ∧
          P_f = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗
            MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame))
      (fun _ => ⌜False⌝)  := by
  have hf248 := raw_slot_add_248_fetch rawPl26.base (fun _ => none)
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  obtain ⟨RestActB, hBmActB⟩ := byteMap_focus_activeByte hwf hg
  refine SepWP.seq (mid := rawPl26.base + allocSlotOff_d0)
    (Mid := fun s1 P1 =>
      s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧ s1.mem = s.mem ∧
      s1.readReg32 .x0 = 2#32 ∧ s1.readReg64 .x2 = g.metaPtr ∧
      s1.readReg32 .x4 = g.freedMask ∧ s1.readReg64 .x5 = g.mem ∧
      (∀ r, r ≠ .x0 → r ≠ .x5 → s1.readReg64 r = s.readReg64 r) ∧
      P1 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame)) ?_ ?_
  · conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
    dsimp only [allocSlotOff_c8, allocSlotOff_d0] at hpc ⊢
    wp_steps
    refine SepWP.done (by simp) (by simp [hrun])
      ⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
       by simp [State.readReg32], by simpa using hx2,
       by simpa [State.readReg32] using hw4, by simp,
       fun r r0 r5 => by
         simp only [State.readReg64_setPC,
           State.readReg64_writeReg64_ne, ne_eq, r0, r5, not_false_eq_true], ?_⟩
    conv => rhs; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hs1_0, hs1_2, hs1_4, hs1_5, hr1, rfl⟩
    have hw1_0 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 0#5)) = 2#32 := hs1_0
    have hw1_4 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 4#5)) = g.freedMask := hs1_4
    obtain ⟨hActAnd, hActMask⟩ := lsl2_sub1_of_byte g.activeByte
    conv => arg 4; rw [coreSt_eq_parts hwf, hBmActB]; simp only [sepConj_assoc]
    dsimp only [allocSlotOff_d0, allocSlotOff_activate] at hpc1 ⊢
    wp_steps
    wp_if hTstNe
    · have hBrkEq : s1.brk = s.brk := hpsp1.1.2.1
      have hwf' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s1.brk liveCost peakCost st :=
        hBrkEq.symm ▸ hwf
      have hs1_22 : s1.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx :=
        (hr1 .x22 (by decide) (by decide)).trans hx22
      refine SepWP.done (by simp) (by simp [hrun1])
        ⟨st, g, hg, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
         hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), AllocSlotStPres.rfl, hScEq, hAv0,
         by simpa [GroupDesc.activeIdx] using hTstNe, hHead,
         by simpa using hs1_2, by simpa using hs1_22,
         fun r r0 r1 _ r3 _ r5 _ => by
           refine Eq.trans ?_ (hr1 r r0 r5)
           simp only [State.readReg64_setPC, State.readReg64_setPState,
             State.readReg64_writeReg64_ne, ne_eq, r0, r1, r3, not_false_eq_true], ?_⟩
      simp only [State.setPC, State.setPState, State.writeReg64] at hwf' ⊢
      conv => rhs; rw [coreSt_eq_parts hwf', hBmActB]; simp only [sepConj_assoc]
    ·
      have hActMask0 : ((2#32 <<< g.activeIdx) - 1#32) &&& g.freedMask = 0#32 := by
        simpa [GroupDesc.activeIdx] using hTstNe
      have hgw := hwf.groups_wf g hg
      have hActLe : g.activeIdx ≤ g.lastIdx := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hActLt : g.activeIdx < g.lastIdx := Classical.byContradiction fun hGe => by
        have hEqIdx : g.activeIdx = g.lastIdx := by omega
        have hEqFr := activeMask_and_freed_of_eq_lastIdx hgw.2.1 hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hEqIdx
        rw [hEqFr] at hActMask0; exact hFrNe hActMask0
      have hs1_22 : s1.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx :=
        (hr1 .x22 (by decide) (by decide)).trans hx22
      have hs1_23 : s1.readReg64 .x23 = BitVec.ofNat 64 sc :=
        (hr1 .x23 (by decide) (by decide)).trans hx23
      obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active (rawAllocatorAddrs rawMpl).ctx st.ctx hwf.ctx_lens.1 hsc g.next
      have hActAddr := active_slot_addr_eq (rawAllocatorAddrs rawMpl).ctx hsc
      have hSwapFoc : ∀ Z : SepProp,
          ((g.mem + 8#64) ↦₈ g.activeByte ∗ (RestActB ∗ Z)) =
            (ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Z) := fun Z => by
        rw [← sepConj_assoc, ← hBmActB]
      conv => arg 4; rw [hSwapFoc, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
      wp_steps
      wp_if hEqSelf
      ·
        have hBrkEq : s1.brk = s.brk := hpsp1.1.2.1
        have hwf' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s1.brk liveCost peakCost st :=
          hBrkEq.symm ▸ hwf
        have hPreEq :
            (((rawAllocatorAddrs rawMpl).ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ (st.ctx.active[sc]'h1) ∗
              RestAct ∗ g.metaPtr ↦₆₄ g.prev ∗ (g.metaPtr + 8#64) ↦₆₄ g.next ∗
              (g.metaPtr + 16#64) ↦₆₄ g.mem ∗ (g.metaPtr + 24#64) ↦₃₂ g.availMask ∗
              (g.metaPtr + 28#64) ↦₃₂ g.freedMask ∗ (g.metaPtr + 32#64) ↦₆₄ g.packedWord ∗
              RestMeta ∗ ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
              MappedSet st.masterDom (OwnedMappedByte st) ∗
              MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame) =
            (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s1.brk liveCost peakCost st ∗
              MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame) := by
          symm
          rw [coreSt_eq_parts hwf', hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]
          simp only [sepConj_assoc]
        conv => arg 4; rw [hPreEq]
        refine SepWP.mono
          (raw_slot_bump_active hsc hg hScEq hHead hAv0 hActLt _ Frame
            (by dsimp only [allocSlotOff_bump]; rfl) (by simp [hrun1])
            (by simpa using hEqSelf.symm) (by simpa using hs1_5)
            (by simp [State.readReg32, BitVec.truncate_eq_setWidth, GroupDesc.activeIdx])
            (by simpa [arm64_norm] using (hmem1 ▸ hcl))) ?_
        rintro sf P_f _ _ ⟨st1, g1, hg1, hrf, hspf, half, hpspf, hPres, _, hg1Sc, hg1Av, hg1Mask, hg1Hd, hfx2, hfr, hPf⟩
        exact ⟨st1, g1, hg1, hrf, hspf.trans hsp1, half.trans hal1, (hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved])).trans hpspf,
          hPres, hg1Sc, hg1Av, hg1Mask,
          hg1Hd,
          hfx2,
          (hfr .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simpa using hs1_22),
          fun r r0 r1 r2 r3 r4 r5 r6 => by
            refine (hfr r r0 r1 r2 r3 r6).trans ?_
            refine Eq.trans ?_ (hr1 r r0 r5)
            simp only [State.readReg64_setPC, State.readReg64_setPState,
              State.readReg64_writeReg64_ne, ne_eq, r0, r1, r3, r4, not_false_eq_true],
          hPf⟩
      ·
        have hNxNe : g.next ≠ g.metaPtr := fun h => hEqSelf h.symm
        obtain ⟨hwfRot, g1, hg1Mem, hg1Meta, hg1Sc, hg1Av0, hg1FrNe, hg1ActEq⟩ :=
          tryAvail_rotate_wf hwf hsc hg hScEq (hHead h1) hAv0 hFrNe
        iterate 3 wp_step
        have hcl1 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s1.mem := hmem1 ▸ hcl
        wp_str64_cl m hm hcl1 hcl2
        wp_steps
        let h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
        let st1 : MallocngSt :=
          { st with
            ctx := { st.ctx with active := st.ctx.active.set sc g.next }
            activeLists := st.activeLists.set sc ((st.activeLists[sc]'h2).tail ++ [g.metaPtr]) }
        have hBrkEq : s1.brk = s.brk := hpsp1.1.2.1
        have hwf1' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s1.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwfRot
        have hg1Wf := hwfRot.groups_wf g1 hg1Mem
        have hg1MaskEq := activeMask_and_freed_of_eq_lastIdx hg1Wf.2.1
          hg1Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hg1ActEq hActLt hNxNe)
        refine SepWP.done (by simp) (by simp [hrun1])
          ⟨st1, g1, hg1Mem, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
           hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]),
           ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1],
            fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1, Cost.GroupsGrpMono.refl _⟩,
           hg1Sc, hg1Av0, by rw [hg1MaskEq]; exact hg1FrNe,
           fun h1' => by simp [st1, hg1Meta],
           by simp [hg1Meta], by simpa using hs1_22,
           fun r r0 r1 r2 r3 r4 r5 _ => by
             refine Eq.trans ?_ (hr1 r r0 r5)
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r3, r4, not_false_eq_true], ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1' ⊢
        have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
        have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
            ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
        have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
            ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
        have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
            MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
        conv => rhs; rw [coreSt_eq_parts hwf1', ← hCtxAbs, ← hBmEq, hBmMeta, GroupDesc.metaBytes_pointsTo, ← hProtEq, ← hMapEq, ← hFix]; simp only [sepConj_assoc]


end CaseStudies.AlloyRlp.Proofs.Raw
