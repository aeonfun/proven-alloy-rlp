module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotBump
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotActiveMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotActive 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [200 → 260]

@[simp, arm64_norm, wp_norm] theorem tierCSlotActive_context [RlpTierCHeapPlaced] :
    tierCSlotActivePl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotActivePl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCSlotActivePC26_rebase_fetch_0xf8 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotActivePC26.rebase b X).fetch (b + 248#64) =
      some (.addSubImm .W64 .ADD .x0 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c0#32) (r :=
    { off := 248, kind := .addLo12, sym := "__malloc_context" }) tierCSlotActivePlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotActive26_code_eq tierCSlotActive26_tree_size tierCSlotActivePlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotActive_context] using
      (blk_target_ext_zero (lib := tierCSlotActiveLib26) (pl := tierCSlotActivePl26)
        (r := { off := 248, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl


/-- Real active-mask dispatch: direct activation, singleton active-index
bump, or full successor rotation, preserving the entire concrete heap. -/
theorem tierCAllocatorVm_slot_active_dispatch [RlpTierCHeapPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hFrNe : g.freedMask ≠ 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = tierCSlotActivePl26.base + 200#64) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = g.metaPtr) (hw4 : s.readReg32 .x4 = g.freedMask)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotActivePC26.rebase tierCSlotActivePl26.base (fun _ => none))
      (tierCSlotActivePl26.base + 264#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
          AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
          g1.sc = sc ∧ g1.availMask = 0#32 ∧
          ((2#32 <<< g1.activeIdx) - 1#32) &&& g1.freedMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          sf.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
            sf.readReg64 r = s.readReg64 r) ∧
          P_f = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗
            MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame))
      (fun _ => ⌜False⌝) := by
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  obtain ⟨RestActB, hBmActB⟩ := byteMap_focus_activeByte hwf hg
  refine SepWP.seq (mid := tierCSlotActivePl26.base + 208#64)
    (Mid := fun s1 P1 =>
      s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ PureStatePres s s1 ∧ s1.mem = s.mem ∧ s1.physMemAvail = s.physMemAvail ∧
      s1.readReg32 .x0 = 2#32 ∧ s1.readReg64 .x2 = g.metaPtr ∧
      s1.readReg32 .x4 = g.freedMask ∧ s1.readReg64 .x5 = g.mem ∧
      (∀ r, r ≠ .x0 → r ≠ .x5 → s1.readReg64 r = s.readReg64 r) ∧
      P1 = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
        MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)) ?_ ?_
  · conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]

    wp_steps
    refine SepWP.done (by simp) (by simp [hrun])
      ⟨by simp, by simp [State.spAligned], psp_rfl, rfl, rfl,
       by simp [State.readReg32], by simpa using hx2,
       by simpa [State.readReg32] using hw4, by simp,
       fun r r0 r5 => by
         simp only [State.readReg64_setPC,
           State.readReg64_writeReg64_ne, ne_eq, r0, r5, not_false_eq_true], ?_⟩
    conv => rhs; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hphys1, hs1_0, hs1_2, hs1_4, hs1_5, hr1, rfl⟩
    have hw1_0 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 0#5)) = 2#32 := hs1_0
    have hw1_4 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 4#5)) = g.freedMask := hs1_4
    obtain ⟨hActAnd, hActMask⟩ := lsl2_sub1_of_byte g.activeByte
    conv => arg 4; rw [coreSt_eq_parts hwf, hBmActB]; simp only [sepConj_assoc]

    wp_steps
    wp_if hTstNe
    · have hBrkEq : s1.brk = s.brk := hpsp1.2.1
      have hwf' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s1.brk liveCost peakCost st :=
        hBrkEq.symm ▸ hwf
      have hs1_22 : s1.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx :=
        (hr1 .x22 (by decide) (by decide)).trans hx22
      refine SepWP.done (by simp) (by simp [hrun1])
        ⟨st, g, hg, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
         hpsp1.trans psp_rfl, congrArg Memory.perm hmem1, hphys1, AllocSlotStPres.rfl, rfl, hScEq, hAv0,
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
      have hs1_22 : s1.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx :=
        (hr1 .x22 (by decide) (by decide)).trans hx22
      have hs1_23 : s1.readReg64 .x23 = BitVec.ofNat 64 sc :=
        (hr1 .x23 (by decide) (by decide)).trans hx23
      obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active tierCEnframeStoreAddrs.ctx st.ctx hwf.ctx_lens.1 hsc g.next
      have hActAddr := active_slot_addr_eq tierCEnframeStoreAddrs.ctx hsc
      have hSwapFoc : ∀ Z : SepProp,
          ((g.mem + 8#64) ↦₈ g.activeByte ∗ (RestActB ∗ Z)) =
            (ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ Z) := fun Z => by
        rw [← sepConj_assoc, ← hBmActB]
      conv => arg 4; rw [hSwapFoc, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
      wp_steps
      wp_if hEqSelf
      ·
        have hBrkEq : s1.brk = s.brk := hpsp1.2.1
        have hwf' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s1.brk liveCost peakCost st :=
          hBrkEq.symm ▸ hwf
        have hPreEq :
            ((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ (st.ctx.active[sc]'h1) ∗
              RestAct ∗ g.metaPtr ↦₆₄ g.prev ∗ (g.metaPtr + 8#64) ↦₆₄ g.next ∗
              (g.metaPtr + 16#64) ↦₆₄ g.mem ∗ (g.metaPtr + 24#64) ↦₃₂ g.availMask ∗
              (g.metaPtr + 28#64) ↦₃₂ g.freedMask ∗ (g.metaPtr + 32#64) ↦₆₄ g.packedWord ∗
              RestMeta ∗ ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
              MappedSet st.masterDom (OwnedMappedByte st) ∗
              MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame) =
            (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s1.brk liveCost peakCost st ∗
              MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame) := by
          symm
          rw [coreSt_eq_parts hwf', hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]
          simp only [sepConj_assoc]
        conv => arg 4; rw [hPreEq]
        refine SepWP.mono
          (tierCAllocatorVm_slot_bump hsc hg hScEq hHead hAv0 hActLt _ Frame
            rfl (by simp [hrun1])
            (by simpa using hEqSelf.symm) (by simpa using hs1_5)
            (by simp [State.readReg32, BitVec.truncate_eq_setWidth, GroupDesc.activeIdx])) ?_
        rintro sf P_f _ _ ⟨st1, g1, hg1, hrf, hspf, half, hpspf, hpermf, hphysf, hPres, hFlow, _, hg1Sc, hg1Av, hg1Mask, hg1Hd, hfx2, hfr, hPf⟩
        exact ⟨st1, g1, hg1, hrf, hspf.trans hsp1, half.trans hal1, (hpsp1.trans psp_rfl).trans hpspf,
          hpermf.trans (congrArg Memory.perm hmem1), hphysf.trans hphys1, hPres, hFlow, hg1Sc, hg1Av, hg1Mask,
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
        wp_steps 3
        wp_str64_perm m1 hm1
        let h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
        let st1 : MallocngSt :=
          { st with
            ctx := { st.ctx with active := st.ctx.active.set sc g.next }
            activeLists := st.activeLists.set sc ((st.activeLists[sc]'h2).tail ++ [g.metaPtr]) }
        have hBrkEq : s1.brk = s.brk := hpsp1.2.1
        have hwf1' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s1.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwfRot
        have hg1Wf := hwfRot.groups_wf g1 hg1Mem
        have hg1MaskEq := activeMask_and_freed_of_eq_lastIdx hg1Wf.2.1
          hg1Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hg1ActEq hActLt hNxNe)
        refine SepWP.done (by simp) (by simp [hrun1])
          ⟨st1, g1, hg1Mem, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
           hpsp1.trans psp_rfl, hm1.trans (congrArg Memory.perm hmem1), hphys1,
           ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1],
            fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1, Cost.GroupsGrpMono.refl _⟩, rfl,
           hg1Sc, hg1Av0, by rw [hg1MaskEq]; exact hg1FrNe,
           fun h1' => by simp [st1, hg1Meta],
           by simp [hg1Meta], by simpa using hs1_22,
           fun r r0 r1 r2 r3 r4 r5 _ => by
             refine Eq.trans ?_ (hr1 r r0 r5)
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r3, r4, not_false_eq_true], ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1' ⊢
        have hFix : MallocngCoreFixedA γ tierCEnframeStoreAddrs st = MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 := rfl
        have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
            ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
        have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
            ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
        have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
            MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
        conv => rhs; rw [coreSt_eq_parts hwf1', ← hCtxAbs, ← hBmEq, hBmMeta, GroupDesc.metaBytes_pointsTo, ← hProtEq, ← hMapEq, ← hFix]; simp only [sepConj_assoc]

end CaseStudies.AlloyRlp.Proofs
